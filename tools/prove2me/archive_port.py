"""Port archived Lean declarations into the hosted Mathlib environment.

The original archive and the hosted replay use separate Lean load paths.
Only independently available hosted modules enter the replay load path.
"""
from collections import defaultdict
import csv
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


IMPORT = re.compile(r"(?m)^import\s+([\w.']+)\s*$")
NAME = re.compile(r"[\w.']+")
AXIOMS = "Classical.choice propext Quot.sound"
CONTEXT = re.compile(
    rb"(?:namespace|section|noncomputable section|end|open|variable|universe|"
    rb"include|omit|set_option|local notation|notation|scoped notation)\b"
)
EXPORTED = re.compile(
    r"^(?:protected\s+|noncomputable\s+)*(?:def|abbrev|structure|"
    r"class|inductive|opaque|instance|theorem|lemma)\s+([\w.']+)"
)
SCOPE_COMMANDS = {"Lean.Parser.Command.namespace", "Lean.Parser.Command.section",
                  "Lean.Parser.Command.end"}


def keep_context(command, piece):
    return command["kind"] in SCOPE_COMMANDS or (
        command["name"] is None and CONTEXT.match(piece) is not None
    )


def definition_exports(code):
    """Index names named in hosted payloads, with their lexical namespaces."""
    prefix = ""
    scopes = []
    for raw in code.splitlines():
        line = raw.strip()
        namespace = re.fullmatch(r"namespace ([\w.']+)", line)
        if namespace:
            scopes.append(prefix)
            prefix += namespace[1] + "."
        elif re.match(r"(?:noncomputable )?section\b", line):
            scopes.append(prefix)
        elif re.fullmatch(r"end(?: [\w.']+)?", line) and scopes:
            prefix = scopes.pop()
        elif exported := EXPORTED.match(line):
            name = exported[1]
            yield name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name

# The frontend supplies byte ranges, so Unicode source and nested proof syntax
# are handled by Lean even when the inventory stores character columns.
ORACLE = r"""
import Lean
open Lean Elab Parser

partial def findKind (stx : Syntax) (kind : SyntaxNodeKind) : Option Syntax :=
  if stx.getKind == kind then some stx
  else stx.getArgs.findSome? (findKind · kind)

unsafe def main (args : List String) : IO UInt32 := do
  let some path := args.head? | return 1
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let input := Parser.mkInputContext (← IO.FS.readFile ⟨path⟩) path
  let (header, state, messages) ← Parser.parseHeader input
  let (env, messages) ← processHeader header {} messages input
  let result ← IO.processCommands input state (Command.mkState env messages {})
  if result.commandState.messages.hasErrors then
    for msg in result.commandState.messages.toList do
      IO.eprintln (← msg.toString)
    return 1
  for cmd in result.commands do
    let some start := cmd.getPos? | continue
    let some finish := cmd.getTailPos? | continue
    let inner := (findKind cmd ``Command.declaration).getD cmd
    let id := (findKind inner ``Command.declId).map (·[0])
    let val := findKind inner ``Command.declValSimple
    let doc := findKind cmd ``Command.docComment
    let offset (stx : Option Syntax) := toJson ((stx.bind (·.getPos?)).map (·.byteIdx))
    IO.println <| (Json.mkObj [
      ("start", toJson start.byteIdx), ("end", toJson finish.byteIdx),
      ("line", toJson (input.fileMap.toPosition start).line),
      ("kind", toJson cmd.getKind.toString),
      ("name", toJson (id.map (·.getId.toString))),
      ("nameStart", offset id),
      ("nameEnd", toJson ((id.bind (·.getTailPos?)).map (·.byteIdx))),
      ("docStart", offset doc),
      ("docEnd", toJson ((doc.bind (·.getTailPos?)).map (·.byteIdx))),
      ("value", offset val)]).compress
  let closures := (result.commandState.scopes.dropLast).map fun scope =>
    if scope.header.isEmpty then "end" else "end " ++ (Name.mkSimple scope.header).toString
  IO.println <| (Json.mkObj [("closures", toJson closures)]).compress
  return 0
"""

REPORT = r"""
open Lean in
private partial def archiveExpr : Expr → Json
  | .bvar i => .arr #["bvar", toJson i]
  | .fvar i => .arr #["fvar", toJson (reprStr i.name)]
  | .mvar i => .arr #["mvar", toJson (reprStr i.name)]
  | .sort u => .arr #["sort", toJson (reprStr u)]
  | .const n us => .arr #["const", toJson (reprStr n), toJson (us.map reprStr)]
  | .app f a => .arr #["app", archiveExpr f, archiveExpr a]
  | .lam _ t b i => .arr #["lambda", archiveExpr t, archiveExpr b, toJson (reprStr i)]
  | .forallE _ t b i => .arr #["pi", archiveExpr t, archiveExpr b, toJson (reprStr i)]
  | .letE _ t v b nd => .arr #["let", archiveExpr t, archiveExpr v, archiveExpr b, toJson nd]
  | .lit (.natVal v) => .arr #["nat", toJson v]
  | .lit (.strVal v) => .arr #["str", toJson v]
  | .mdata _ e => archiveExpr e
  | .proj n i s => .arr #["proj", toJson (reprStr n), toJson i, archiveExpr s]

open Lean in
private partial def archiveBinderKinds : Expr → List String
  | .forallE _ _ body kind =>
    (match kind with
     | .default => "explicit"
     | .implicit => "implicit"
     | .strictImplicit => "implicit"
     | .instImplicit => "instance") :: archiveBinderKinds body
  | .mdata _ body => archiveBinderKinds body
  | _ => []

open Lean Meta in
run_meta do
  let env ← getEnv
  let name := NAME
  let info ← getConstInfo name
  let mut pending := [name]
  let mut seen : Std.HashSet Name := {}
  let mut signatures : Array (String × String) := #[]
  while let head :: tail := pending do
    pending := tail
    if seen.contains head then continue
    seen := seen.insert head
    let some decl := env.find? head | continue
    let origin := (env.getModuleIdxFor? head).bind fun i => env.header.moduleNames[i.toNat]?
    let isProject := origin.isNone || origin.any fun n =>
      ([`MarkovScattering, `Definitions, `Theorems] : List Name).any (·.isPrefixOf n)
    unless head == name || isProject do continue
    let type := decl.type
    let value := match decl with
      | .defnInfo x => some x.value
      | .opaqueInfo x => some x.value
      | _ => none
    let schema := match decl with
      | .inductInfo x => reprStr (x.numParams, x.numIndices, x.ctors)
      | .ctorInfo x => reprStr (x.induct, x.cidx, x.numParams, x.numFields)
      | _ => ""
    let constructors := match decl with
      | .inductInfo x => x.ctors
      | _ => []
    pending := type.getUsedConstants.toList ++ (value.map (·.getUsedConstants.toList)).getD []
      ++ constructors ++ pending
    let label := if head == name then "" else head.toString
    signatures := signatures.push (label, (Json.arr #[toJson decl.levelParams, archiveExpr type,
      toJson (value.map archiveExpr), toJson schema]).compress)
  let pretty ← withOptions (fun o => o
    |>.setBool `pp.fullNames true |>.setBool `pp.universes true |>.set `pp.width (100 : Nat)) do
    ppExpr info.type
  let binders ← forallTelescope info.type fun archiveLocalVariables _ =>
    archiveLocalVariables.mapM fun v => do
      let decl ← v.fvarId!.getDecl
      return Json.arr #[toJson decl.userName.toString, toJson (← isProp decl.type),
        toJson decl.binderInfo.isInstImplicit]
  let heads := info.type.getUsedConstants.toList.filterMap fun used =>
    (env.find? used).map fun d => (used.toString, toJson (archiveBinderKinds d.type))
  let axioms ← Lean.collectAxioms name
  logInfo <| "ARCHIVE_REPORT " ++ (Json.mkObj [
    ("type", toJson pretty.pretty), ("signatures", toJson signatures),
    ("binders", toJson binders), ("headBinders", Json.mkObj heads),
    ("axioms", toJson (axioms.map Name.toString))]).compress
"""


class PortError(ValueError):
    """The candidate needs a specific compatibility, packaging, or proof review."""


class Porter:
    def __init__(self, repo: Path, area: Path, cache: Path):
        self.repo = Path(repo).resolve()
        self.area = Path(area).resolve()
        self.cache = Path(os.environ.get("ARCHIVE_LAKE_PROJECT", cache)).resolve()
        self.original = self.repo / "original-lean-4.24"
        self.archive_build = Path(os.environ.get("ARCHIVE_BUILD_ROOT", self.cache / "archive-build"))
        if (self.archive_build / "build/MarkovScattering").is_dir():
            self.archive_build /= "build"
        self.lean = os.environ.get("ARCHIVE_LEAN_BIN") or shutil.which("lean")
        if self.lean and Path(self.lean).is_dir():
            self.lean = Path(self.lean) / "lean"
        if not self.lean:
            raise PortError("Set ARCHIVE_LEAN_BIN to the Lean 4.33.1 executable")
        version = subprocess.check_output([self.lean, "--version"], text=True)
        if not re.search(r"\bversion 4\.33\.1,", version):
            raise PortError("Expected Lean 4.33.1, received " + version.strip())
        self.work = TemporaryDirectory(prefix="archive-port-")
        self.root = Path(self.work.name)
        self.host = self.root / "host"
        self.host.mkdir()
        self.oracle = self.root / "Oracle.lean"
        self.oracle.write_text(ORACLE)
        packages = self.cache / ".lake/packages"
        if not packages.is_dir():
            raise PortError("Missing Mathlib package cache at " + str(packages))
        manifest = json.loads((self.cache / "lake-manifest.json").read_text())
        revision = next((p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"), None)
        if revision != "0df444a360eaa60ab8c11dca51a86af692955474":
            raise PortError("Unexpected Mathlib revision " + str(revision))
        self.paths = [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir()]
        self.maps = {}
        self.scope_closures = {}
        self.external_imports = {}
        self.graph = {}
        with (self.repo / "catalog/mission-modules.tsv").open() as stream:
            self.archive_hashes = {r["module"]: r["source_sha256"]
                                   for r in csv.DictReader(stream, delimiter="\t")}
        with gzip.open(self.area / "extraction/decl_graph.jsonl.gz", "rt") as stream:
            for line in stream:
                row = json.loads(line)
                self.graph[row["name"]] = row
        catalog = json.loads((self.repo / "catalog/prove2me.json").read_text())
        self.public = {row["platform_name"] for row in catalog.get("entries", [])
                       if row["status"] == "Proved"}
        self.definitions = {}
        self.providers = defaultdict(set)
        self.module_exports = {}
        self.theorems = {}
        self.compiled = set()
        self.bundles = {}
        self.awaiting_publication = {}
        self.load_bundles()

    def receipt(self, name):
        file = self.area / "release-receipts" / (name + ".json")
        return json.loads(file.read_text()) if file.is_file() else {}

    def load_bundles(self):
        for bundle in sorted(self.area.glob("*-release/*.json")):
            stat = bundle.stat()
            revision = stat.st_mtime_ns, stat.st_size
            if self.bundles.get(bundle) == revision:
                continue
            data = json.loads(bundle.read_text())
            self.bundles[bundle] = revision
            if not isinstance(data, dict):
                continue
            for row in data.get("definitions", []):
                if not isinstance(row, dict) or not {"definition_name", "definition"} <= row.keys():
                    continue
                self.awaiting_publication[("definition", row["definition_name"])] = row
            for row in data.get("problems", []):
                if not isinstance(row, dict) or not {"theorem_name", "solution"} <= row.keys():
                    continue
                receipt = self.receipt(row['theorem_name'])
                if receipt.get('payload_sha256') and receipt['payload_sha256'] != hashlib.sha256(json.dumps(row, sort_keys=True).encode()).hexdigest():
                    continue
                self.awaiting_publication[("theorem", row["theorem_name"])] = row
        for (kind, name), row in list(self.awaiting_publication.items()):
            receipt = self.receipt(name)
            if kind == "definition":
                if receipt.get("publication_status") != "PUBLISHED":
                    continue
                code = row["definition"]
                module = "Definitions.Def_" + name
                previous = self.definitions.setdefault(module, code)
                if code != previous:
                    raise PortError("Conflicting hosted definition payloads for " + name)
                exports = set(definition_exports(code))
                self.module_exports[module] = exports
                for export in exports:
                    self.providers[export].add(module)
            else:
                if name not in self.public and receipt.get("proof_status") != "ACCEPTED":
                    continue
                module = "Theorems.Thm_" + name.replace(".", "_")
                self.theorems[module] = row
                self.module_exports[module] = {name, *definition_exports(row["solution"])}
            del self.awaiting_publication[(kind, name)]

    def run(self, options, project=False, cwd=None, description="Lean verification"):
        paths = [self.archive_build] if project else [self.host]
        env = {**os.environ,
               "LEAN_PATH": os.pathsep.join(map(str, paths + self.paths)),
               "PATH": str(Path(self.lean).resolve().parent) + os.pathsep + os.environ["PATH"]}
        try:
            result = subprocess.run([self.lean, *map(str, options)],
                                    cwd=cwd or self.host, env=env, capture_output=True,
                                    text=True, timeout=180)
        except subprocess.TimeoutExpired as exc:
            raise PortError(description + " timed out") from exc
        output = result.stdout + result.stderr
        if result.returncode or "declaration uses sorry" in output:
            error = next((s for s in output.splitlines() if "error" in s or "sorry" in s),
                         output.strip() or f"exit {result.returncode}")
            raise PortError(description + ": " + error)
        return result.stdout

    def archive_source(self, module):
        return self.original / Path(*module.split(".")).with_suffix(".lean")

    def archive_imports(self, module):
        if module not in self.external_imports:
            imports = set()
            for item in IMPORT.findall(self.archive_source(module).read_text()):
                if item == "MarkovScattering" or item.startswith("MarkovScattering."):
                    imports.update(self.archive_imports(item))
                else:
                    imports.add(item)
            self.external_imports[module] = sorted(imports)
        return self.external_imports[module]

    def commands(self, module):
        if module not in self.maps:
            source = self.archive_source(module)
            output = self.run(["--run", self.oracle, source], project=True, cwd=self.original,
                              description="Archived command extraction for " + module)
            *commands, ending = map(json.loads, output.splitlines())
            self.maps[module] = commands
            self.scope_closures[module] = ending["closures"]
        return self.maps[module]

    def report(self, code, name, project=False, expected=None, axioms=True, exact_name=False):
        path = self.root / ("Original.lean" if project else "Replay.lean")
        report = REPORT.replace("NAME", ("`" if exact_name else "``") + name)
        audit = ""
        if expected:
            proof_name = ("`" if exact_name else "``") + name
            audit = f"""\nopen Lean Meta in
run_meta do
  let some proof := (← getEnv).find? {proof_name}
    | throwError "hosted proof does not export the root declaration {name}"
  let expected ← getConstInfo ``{expected}
  unless ← isDefEq proof.type expected.type do
    throwError "hosted solution type differs from published statement"
"""
        path.write_text("import Lean.Util.CollectAxioms\n" + code + "\n" + report + audit)
        output = self.run([path], project=project, description="Kernel check of " + name)
        row = next((json.loads(line.split("ARCHIVE_REPORT ", 1)[1]) for line in output.splitlines()
                    if "ARCHIVE_REPORT " in line), None)
        if row is None:
            raise PortError("Lean report missing for " + name)
        unexpected = set(row["axioms"]) - set(AXIOMS.split())
        if axioms and unexpected:
            raise PortError("Unexpected axioms in " + name + ": " + ", ".join(sorted(unexpected)))
        row["signatures"] = dict(row["signatures"])
        return row

    def replay_solution(self, code, expected_type):
        source = self.host / "ArchiveCheckedSolution.lean"
        compiled = source.with_suffix(".olean")
        source.write_text(code)
        try:
            self.run(["-o", compiled, source], description="Compile hosted solution")
            return self.report(
                "import ArchiveCheckedSolution\nprivate axiom archiveExpectedType :\n  "
                + expected_type + "\n",
                "solution", expected="archiveExpectedType", exact_name=True,
            )
        finally:
            source.unlink(missing_ok=True)
            compiled.unlink(missing_ok=True)

    def host_module(self, module, visiting=()):
        if module in self.compiled:
            return
        if module in visiting:
            raise PortError("Cyclic hosted dependencies at " + module)
        if module.startswith("Definitions."):
            code = self.definitions.get(module)
        else:
            row = self.theorems.get(module)
            code = None
            if row:
                name = row["theorem_name"]
                code, renamed = re.subn(r"(?m)^theorem (_root_\.)?solution\b",
                                       r"private theorem \1solution", row["solution"])
                if renamed != 1:
                    raise PortError("Cannot identify unique solution theorem in " + module)
                code += "\nalias " + name + " := solution\n"
        if code is None:
            raise PortError("Missing locally replayable published module " + module)
        for item in IMPORT.findall(code):
            if item.startswith(("Theorems.", "Definitions.")):
                self.host_module(item, (*visiting, module))
            elif item.startswith("MarkovScattering"):
                raise PortError("Hosted dependency contains archived project import " + item)
        file = self.host / Path(*module.split(".")).with_suffix(".lean")
        file.parent.mkdir(exist_ok=True)
        file.write_text(code)
        self.run(["-o", file.with_suffix(".olean"), file], description="Published module " + module)
        self.compiled.add(module)

    def dependency_plan(self, name, module):
        preamble = set()
        proof = set()
        helpers = set()
        seen = set()

        def visit(dep, in_type):
            if (dep, in_type) in seen or dep == name:
                return
            seen.add((dep, in_type))
            node = self.graph.get(dep)
            if node is None:
                raise PortError("Dependency absent from archived graph: " + dep)
            if node["kind"] == "axiom":
                raise PortError("Archived dependency is a project axiom: " + dep)
            target = preamble if in_type else proof
            if not node["isPrivate"]:
                hosted_theorem = "Theorems.Thm_" + dep.replace(".", "_")
                if hosted_theorem in self.theorems and not self.exposes(hosted_theorem, name):
                    target.add(hosted_theorem)
                    for other in node["typeDeps"]:
                        visit(other, in_type)
                    return
                if definition := self.definition_module(node, excluding=name):
                    target.add(definition)
                    return
            if not in_type and node["module"] == module and (
                node["isPrivate"] or node["kind"] == "theorem"
            ):
                helpers.add(dep)
                for other in node["typeDeps"] + node["valueDeps"]:
                    visit(other, False)
                return
            raise PortError("No hosted module for archived dependency " + dep)

        node = self.graph[name]
        for dep in node["typeDeps"]:
            visit(dep, True)
        for dep in node["valueDeps"]:
            visit(dep, False)
        return preamble, proof, helpers

    def exposes(self, module, name, visited=None, namespace=False):
        if visited is None:
            visited = set()
        if module in visited:
            return False
        visited.add(module)
        exports = self.module_exports.get(module, ())
        if name in exports or (namespace and any(n.startswith(name + ".") for n in exports)):
            return True
        code = self.definitions.get(module)
        if code is None:
            code = self.theorems.get(module, {}).get("solution", "")
        return any(self.exposes(item, name, visited, namespace) for item in IMPORT.findall(code)
                   if item.startswith(("Theorems.", "Definitions.")))

    def context(self, piece, imports, locals):
        text = piece.decode()
        plain_open = re.fullmatch(r"open ([\w.']+(?: +[\w.']+)*)", text)
        if not plain_open or plain_open[1].startswith("scoped "):
            return text
        names = [name for name in plain_open[1].split()
                 if not name.startswith("MarkovScattering.")
                 or any(n.startswith(name + ".") for n in locals)
                 or any(self.exposes(m, name, namespace=True) for m in imports)]
        return "open " + " ".join(names) if names else ""

    def definition_module(self, node, excluding=None):
        if node["isPrivate"]:
            return None
        exported = node["userName"]
        while exported:
            choices = [p for p in self.providers.get(exported, ())
                       if excluding is None or not self.exposes(p, excluding)]
            if choices:
                return min(choices, key=lambda p: (len(self.module_exports[p]), p))
            # Constructors, projections, and recursors may be generated
            # from a declaration whose source contains only the parent.
            exported = exported.rpartition(".")[0]
            parent = self.graph.get(exported)
            if parent and parent["kind"] != "inductive":
                # Equation compiler lemmas are supplied by the parent definition.
                if not re.fullmatch(r'eq_\d+', node['userName'].removeprefix(exported + '.')):
                    break
        return None

    @staticmethod
    def header(modules):
        return "".join(f"import {item}\n" for item in sorted(set(modules)))

    def prepare_interface(self, dependency, for_theorem=None):
        """Prepare a checked definition payload for a missing archived dependency."""
        self.load_bundles()
        root = self.graph.get(dependency)
        if not root or root["isPrivate"] or root["kind"] not in {"def", "inductive", "opaque"}:
            raise PortError("Expected an archived public definition: " + dependency)
        if self.definition_module(root, excluding=for_theorem):
            raise PortError("A published definition already provides " + dependency)
        module = root["module"]
        raw = self.archive_source(module).read_bytes()
        source_hash = hashlib.sha256(raw).hexdigest()
        if self.archive_hashes.get(module) != source_hash:
            raise PortError("Archived source SHA-256 differs from inventory for " + module)
        commands = self.commands(module)
        retained = set()
        exports = set()
        imports = set(self.archive_imports(module))
        pending = [dependency]
        seen = set()
        docstring = None
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            node = self.graph.get(name)
            if not node or node["kind"] == "axiom":
                raise PortError("Interface has an unresolved or axiomatic dependency " + name)
            if hosted := self.definition_module(node, excluding=for_theorem):
                imports.add(hosted)
                continue
            theorem = "Theorems.Thm_" + name.replace(".", "_")
            if theorem in self.theorems and not (
                for_theorem and self.exposes(theorem, for_theorem)
            ):
                imports.add(theorem)
                continue
            if node["module"] != module:
                raise PortError("Interface needs an earlier hosted module for " + name)
            exported = node["userName"]
            while exported:
                matching = [c for c in commands if c["line"] == node["startLine"] and
                            c["name"] in {exported, exported.rsplit(".", 1)[-1]}]
                if len(matching) == 1:
                    break
                exported = exported.rpartition(".")[0]
            if not exported:
                raise PortError("Could not recover archived interface command for " + name)
            retained.add(matching[0]["start"])
            if not node["isPrivate"]:
                exports.add(name)
            if name == dependency and matching[0]["docStart"] is not None:
                command = matching[0]
                text = raw[command["docStart"]:command["docEnd"]].decode()
                docstring = text.strip().removeprefix("/--").removesuffix("-/").strip()
            pending.extend(node["typeDeps"] + node["valueDeps"])
        parts = [self.header(imports)]
        final_line = root["endLine"]
        first_line = root["startLine"]
        for command in commands:
            piece = raw[command["start"]:command["end"]]
            if command["start"] in retained:
                first_line = min(first_line, command["line"])
                final_line = max(final_line, raw.count(b"\n", 0, command["end"]) + 1)
                parts.append(piece.decode())
            elif not keep_context(command, piece):
                continue
            else:
                parts.append(self.context(piece, imports, exports))
        code = "\n".join(parts) + "\n"
        for item in imports:
            if item.startswith(("Theorems.", "Definitions.")):
                self.host_module(item)
        archived = self.report("import " + module, dependency, project=True)
        hosted = self.report(code, dependency)
        if archived["signatures"] != hosted["signatures"]:
            raise PortError("Prepared interface differs from archived kernel constants for " + dependency)
        digest = hashlib.sha256(code.encode()).hexdigest()[:12]
        name = "MarkovScattering_ArchiveInterface_" + module.rsplit(".", 1)[-1] + "_" + digest
        source = ("https://github.com/gahljust/markov-scattering-proofs/blob/"
                  "18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/"
                  + str(self.archive_source(module).relative_to(self.original))
                  + f"#L{first_line}-L{final_line}")
        return dict(definition_name=name, definition=code, source=source,
                    archive_declaration=dependency, docstring=docstring,
                    source_sha256=source_hash, exports=sorted(exports))

    def port(self, candidate):
        module, name = candidate["module"], candidate["declaration"]
        if not NAME.fullmatch(name) or not NAME.fullmatch(module):
            raise PortError("Unsupported Lean name " + name)
        source = self.archive_source(module)
        raw = source.read_bytes()
        if hashlib.sha256(raw).hexdigest() != candidate["source_sha256"]:
            raise PortError("Archived source SHA-256 differs from inventory for " + module)
        if not (self.archive_build / Path(*module.split(".")).with_suffix(".olean")).is_file():
            raise PortError("No Lean 4.33.1 archived module object for " + module)
        node = self.graph.get(name)
        if not node or node["module"] != module or node["kind"] != "theorem" or node["isPrivate"]:
            raise PortError("Inventory declaration is not a public theorem in the archive: " + name)
        try:
            preamble, proof, helpers = self.dependency_plan(name, module)
        except PortError:
            self.load_bundles()
            preamble, proof, helpers = self.dependency_plan(name, module)
        commands = self.commands(module)
        leaf = name.rsplit(".", 1)[-1]
        line = int(candidate["start_line"])
        matches = [c for c in commands if c["name"] in {leaf, name} and c["line"] == line]
        if len(matches) != 1 or matches[0]["value"] is None:
            raise PortError("Could not identify one Lean theorem command with a simple body: " + name)
        target = matches[0]
        if not re.match(rb"\s*:=", raw[target["value"]:target["end"]]):
            raise PortError("Unsupported theorem body for " + name)
        keep = {}
        for helper in helpers:
            node = self.graph[helper]
            leaf = node["userName"].rsplit(".", 1)[-1]
            found = [c for c in commands if c["name"] in {leaf, node["userName"]} and
                     c["line"] == node["startLine"]]
            if len(found) != 1:
                raise PortError("Could not locate archived helper command " + helper)
            keep[found[0]["start"]] = helper
        for item in preamble | proof:
            self.host_module(item)
        original = self.report("import " + module, name, project=True)
        externals = self.archive_imports(module)
        preamble_code = self.header([*preamble, *externals])
        statement = f"theorem {name} :\n  " + original["type"].replace("\n", "\n  ") + " := by sorry\n"
        pieces = [self.header([*preamble, *proof, *externals])]
        for command in commands:
            piece = raw[command["start"]:command["end"]]
            if command is target:
                before = raw[command["start"]:command["nameStart"]]
                after = raw[command["nameEnd"]:command["end"]]
                before = re.sub(rb"\b(theorem|lemma)(\s*)$", rb"private \1\2", before)
                piece = before + b"_root_.archivePortProof" + after
            elif command["start"] in keep:
                helper = self.graph[keep[command["start"]]]
                if not helper["isPrivate"]:
                    before = raw[command["start"]:command["nameStart"]]
                    tail = raw[command["nameStart"]:command["end"]]
                    piece = re.sub(rb"\b(theorem|lemma)(\s*)$", rb"private \1\2", before) + tail
            elif not keep_context(command, piece):
                continue
            else:
                pieces.append(self.context(piece, preamble | proof, {name, *helpers}))
                continue
            pieces.append(piece.decode())
        pieces.extend(self.scope_closures[module])
        expected_type = original["type"].replace("\n", "\n  ")
        solution = "\n".join(pieces) + (
            f"\ntheorem solution :\n  {expected_type} := @archivePortProof\n"
        )
        replay = self.replay_solution(solution, expected_type)
        if original["signatures"] != replay["signatures"]:
            changed = sorted(
                dep or name for dep in original["signatures"].keys() | replay["signatures"].keys()
                if original["signatures"].get(dep) != replay["signatures"].get(dep)
            )
            raise PortError("Archived and hosted kernel signatures differ: " + ", ".join(changed))
        # Check the actual publication context separately from proof-only imports.
        published = self.report(preamble_code + f"axiom {name} :\n  " + expected_type,
                                name, axioms=False)
        if original["signatures"] != published["signatures"]:
            raise PortError("Published statement uses a different kernel signature for " + name)
        requires = sorted(self.theorems[item]["theorem_name"] for item in preamble | proof
                          if item in self.theorems)
        return dict(theorem_name=name, preamble=preamble_code, formal_statement=statement,
                    solution=solution, requires=requires, type_pretty=original["type"],
                    kernel_signature=published["signatures"][""],
                    binder_metadata=original["binders"], head_binders=original["headBinders"])
