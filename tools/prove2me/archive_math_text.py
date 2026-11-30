"""Render the verified kernel proposition for an archived theorem.

The mathematical statement comes from the checked Lean Expr. Source comments
supply context and names for the mathematical objects used in that statement.
"""

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re

from archive_metadata import REUSE, theorem_title


class RenderError(ValueError):
    pass


_TYPES = {
    "Nat": "ℕ", "Int": "ℤ", "Rat": "ℚ", "Real": "ℝ", "Complex": "ℂ",
    "Bool": "the booleans", "Unit": "the singleton type", "True": "true", "False": "false",
    "Complex.I": "i", "Real.pi": "π", "Filter.atTop": "+∞", "Filter.atBot": "−∞",
}
_FUNCTIONS = {
    "Real.sin": "sin", "Real.cos": "cos", "Real.tan": "tan", "Real.exp": "exp",
    "Real.sinh": "sinh", "Real.cosh": "cosh", "Real.tanh": "tanh", "Real.log": "log",
    "Real.sqrt": "√", "Complex.exp": "exp", "Complex.re": "Re", "Complex.im": "Im",
    "Complex.conj": "complex conjugate", "Complex.normSq": "squared complex norm",
    "List.length": "length", "Finset.card": "cardinality", "Fintype.card": "cardinality",
    "Set.Icc": "closed interval", "Set.Ioo": "open interval", "Set.Ioc": "left-open interval",
    "Set.Ico": "right-open interval", "Set.singleton": "singleton",
    "List.reverse": "list reversal", "List.append": "list concatenation",
    "abs": "absolute value", "Filter.Tendsto": "converges along the given filters",
    "nhds": "neighborhood filter", "Filter.principal": "principal filter",
    "Function.Injective": "injectivity", "Function.Surjective": "surjectivity",
    "Function.Bijective": "bijectivity", "Function.Involutive": "involutivity",
    "Monotone": "monotonicity", "Antitone": "antitonicity",
    "HasSum": "convergence of the series to its sum", "Summable": "summability",
    "Continuous": "continuity", "ContinuousAt": "continuity at a point",
    "Finset.Nonempty": "nonemptiness", "Set.Nonempty": "nonemptiness",
    "Matrix.det": "determinant", "Matrix.IsHermitian": "Hermitian symmetry",
    "Matrix.transpose": "transpose", "Matrix.conjTranspose": "conjugate transpose",
    "Relation.ReflTransGen": "reachability by a finite path (including length zero)",
    "Matrix.mulVec": "matrix times column vector", "Matrix.vecMul": "row vector times matrix",
    "Norm.norm": "norm", "Star.star": "adjoint", "Finset.filter": "finite subset selected by",
    "Function.comp": "function composition", "List.Nodup": "absence of duplicate entries",
    "Set.InjOn": "injectivity on a set", "Set.SurjOn": "surjectivity onto a set",
    "Set.BijOn": "bijection between sets", "Set.range": "range",
    "Finset.image": "finite image", "Finset.erase": "erasure from finite set",
    "Finset.range": "initial segment of natural numbers", "Set.preimage": "preimage",
    "Subtype.val": "underlying value", "Quotient.mk": "equivalence class",
    "List.map": "pointwise list image", "List.sum": "list sum", "List.prod": "list product",
}
_RELATIONS = {
    "Eq": "=", "Ne": "≠", "LT.lt": "<", "LE.le": "≤", "Membership.mem": "∈",
    "HasSubset.Subset": "⊆", "HasSSubset.SSubset": "⊊", "Dvd.dvd": "divides",
    "Set.Disjoint": "is disjoint from", "Disjoint": "is disjoint from",
}
_INFIX = {
    "HAdd.hAdd": "+", "Add.add": "+", "HSub.hSub": "−", "Sub.sub": "−",
    "HMul.hMul": "·", "Mul.mul": "·", "HDiv.hDiv": "/", "Div.div": "/",
    "HPow.hPow": "^", "Pow.pow": "^", "HSMul.hSMul": "·", "SMul.smul": "·",
    "Union.union": "∪", "Inter.inter": "∩", "SDiff.sdiff": "∖", "HAppend.hAppend": "⧺",
}
_CLASSES = {
    "Fintype": "is finite", "Finite": "is finite", "DecidableEq": "has decidable equality",
    "Nonempty": "is nonempty", "AddCommGroup": "is an additive abelian group",
    "AddCommMonoid": "is an additive commutative monoid", "CommGroup": "is an abelian group",
    "LinearOrderedField": "is a linearly ordered field", "Field": "is a field",
    "DivisionRing": "is a division ring", "CommRing": "is a commutative ring",
    "Ring": "is a ring", "CommSemiring": "is a commutative semiring",
    "Semiring": "is a semiring", "IsStrictOrderedRing": "is strictly ordered as a ring",
    "IsOrderedRing": "is ordered as a ring", "LinearOrder": "is linearly ordered",
    "PartialOrder": "is partially ordered", "TopologicalSpace": "has a topology",
    "MeasurableSpace": "has a measurable structure", "Decidable": "is decidable",
    "CompleteSpace": "is complete", "MetricSpace": "is a metric space",
    "PseudoMetricSpace": "is a pseudometric space", "NormedAddCommGroup": "is a normed additive abelian group",
    "NormedRing": "is a normed ring", "Inhabited": "has a designated element",
    "NeZero": "is nonzero", "Unique": "has exactly one element",
}
_DOMAIN_HEADS = {
    "Fin", "ZMod", "List", "Option", "Set", "Finset", "Prod", "Sum", "Matrix", "Filter",
    "Equiv", "Equiv.Perm", "Subgroup", "SimpleGraph", "Polynomial", "Multiset", "Subtype", "AddMonoidHom",
}
_PROJECT = ("MarkovScattering.",)
_IDENTIFIER = re.compile(r"[^\W\d]\w*(?:['′.][\w']+)*['′]*\Z")


def _constant(expr):
    if expr[0] != "const":
        return None
    return expr[1].removeprefix("`")


def _application(expr):
    arguments = []
    while expr[0] == "app":
        arguments.append(expr[2])
        expr = expr[1]
    return expr, list(reversed(arguments))


def _mentions(expr, index=0):
    tag = expr[0]
    if tag == "bvar":
        return expr[1] == index
    if tag == "app":
        return _mentions(expr[1], index) or _mentions(expr[2], index)
    if tag in {"pi", "lambda"}:
        return _mentions(expr[1], index) or _mentions(expr[2], index + 1)
    if tag == "let":
        return _mentions(expr[1], index) or _mentions(expr[2], index) or _mentions(expr[3], index + 1)
    if tag == "proj":
        return _mentions(expr[3], index)
    return False


def _is_zero_level(expr):
    return expr[0] == "sort" and expr[1] in {"Lean.Level.zero", ".zero", "zero", "0"}


def _complete_comment(comment):
    blocks = re.split(r"\n\s*\n", comment)
    for block in blocks:
        text = " ".join(block.split())
        if (
            text.endswith((".", "!", "?")) and not text.startswith(("#", "-", "*"))
            and not re.match(r"(?i)(?:proof|todo|see|helper)\b", text)
        ):
            return text
    return ""


@dataclass
class Symbol:
    text: str
    assumption: bool = False


class Renderer:
    def __init__(self, heads, glossary, module):
        self.heads = heads
        self.glossary = glossary
        self.module = module
        self.used = {}
        self.names = set()
        self.reserved = set()
        self.references = set()
        self.conventions = set()

    def symbol(self, preferred="", assumption=False, instance=False):
        base = preferred if _IDENTIFIER.fullmatch(preferred) and "." not in preferred else ""
        if base in {"_", "inst", "this"} or base.startswith(("inst_", "a_")):
            base = ""
        if not base:
            base = "instance" if instance else "hypothesis" if assumption else "x"
        name = base
        suffix = 1
        while name in self.names or (not preferred and name in self.reserved):
            suffix += 1
            name = f"{base}{suffix}"
        self.names.add(name)
        return Symbol(name, assumption)

    def domain(self, expr, scope):
        head, _ = _application(expr)
        name = _constant(head)
        if expr[0] == "sort":
            return "propositions" if _is_zero_level(expr) else "a type"
        if expr[0] == "pi":
            return self.binder(expr, scope, 0, as_domain=True)
        if name in _CLASSES:
            args = self.explicit(name, _application(expr)[1])
            if name == "NeZero" and args:
                return f"{self.render(args[-1], scope)} is nonzero"
            if len(args) == 1:
                return f"{self.render(args[0], scope)} {_CLASSES[name]}"
        if name in {"Module", "Algebra"}:
            args = self.explicit(name, _application(expr)[1])
            if len(args) == 2:
                first, second = (self.render(arg, scope) for arg in args)
                return f"{second} is {'a module' if name == 'Module' else 'an algebra'} over {first}"
        return self.render(expr, scope)

    def explicit(self, name, args, infer_types=False):
        # Instance dictionaries supply the operations already declared in the hypotheses.
        # An implicit *value* parameter remains visible unless a specialized case preserves
        # it through natural notation (e.g. the element type in a finite sum).
        kinds = self.heads.get(name, ())
        drop = {"instance", "implicit"} if infer_types else {"instance"}
        return [arg for pos, arg in enumerate(args)
                if pos >= len(kinds) or kinds[pos] not in drop]

    def label(self, name):
        if name in _FUNCTIONS:
            self.used.setdefault(name, (_FUNCTIONS[name], ""))
            return _FUNCTIONS[name]
        if not name.startswith(_PROJECT):
            raise RenderError(f"no mathematical rendering for {name}")
        leaf = name.rsplit(".", 1)[-1]
        info = self.glossary.get(name) or self.glossary.get(leaf)
        words = theorem_title(leaf).split()
        if not info and (len(leaf) < 4 or not all(any(c.islower() for c in word) for word in words)):
            raise RenderError(f"add an original-source glossary description for {name}")
        label = re.sub(r"([a-z\d])([A-Z])", r"\1 \2", leaf).replace("_", " ")
        if not re.fullmatch(r"[\w '′]+", label):
            raise RenderError(f"add a readable source symbol for {name}")
        if any(existing == label for existing, _ in self.used.values()) and name not in self.used:
            label = name.rsplit(".", 2)[-2] + " " + label
        self.used[name] = (label, info or "")
        return label

    def render(self, expr, scope, depth=0):
        if depth > 95:
            raise RenderError("formula nesting exceeds the description renderer")
        tag = expr[0]
        if tag == "bvar":
            if expr[1] >= len(scope):
                raise RenderError("unbound kernel expression variable")
            text = scope[-expr[1] - 1].text
            self.references.add(text)
            return text
        if tag == "nat":
            return str(expr[1])
        if tag == "str":
            return json.dumps(expr[1], ensure_ascii=False)
        if tag == "sort":
            return self.domain(expr, scope)
        if tag in {"pi", "lambda", "let"}:
            return self.binder(expr, scope, depth)
        if tag == "proj" and expr[1].removeprefix("`") == "Prod" and expr[2] in {0, 1}:
            return f"component {expr[2] + 1} of {self.render(expr[3], scope, depth + 1)}"
        head, args = _application(expr)
        name = _constant(head)
        if name:
            return self.call(name, args, scope, depth)
        if head[0] == "bvar":
            target = self.render(head, scope, depth + 1)
            return f"{target}({self.arguments(args, scope, depth)})"
        raise RenderError(f"unhandled elaborated expression form {tag}")

    def arguments(self, args, scope, depth):
        return ", ".join(self.render(arg, scope, depth + 1) for arg in args)

    def binder(self, expr, scope, depth, as_domain=False):
        tag, domain = expr[:2]
        body = expr[3] if tag == "let" else expr[2]
        var = self.symbol()
        domain_text = self.domain(domain, scope)
        if tag == "let":
            value = self.render(expr[2], scope, depth + 1)
            return f"with {var.text} = {value}, {self.render(body, [*scope, var], depth + 1)}"
        if tag == "pi" and not _mentions(body):
            if as_domain:
                result = self.domain(body, [*scope, var])
                return f"functions from {domain_text} to {result}"
            result = self.render(body, [*scope, var], depth + 1)
            head, _ = _application(domain)
            name = _constant(head)
            if name in {*_RELATIONS, "And", "Or", "Iff", "Not", "Exists", "True", "False"}:
                return f"if {domain_text}, then {result}"
        result = self.domain(body, [*scope, var]) if as_domain else self.render(body, [*scope, var], depth + 1)
        prefix = "functions indexed by" if as_domain else "for every" if tag == "pi" else "the function sending"
        connector = "," if tag == "pi" else " to"
        return f"{prefix} {var.text} in {domain_text}{connector} {result}"

    def quantify(self, function, scope, depth):
        if function[0] != "lambda":
            raise RenderError("quantifier or sum has no explicit binding scope")
        var = self.symbol()
        typ = self.domain(function[1], scope)
        body = self.render(function[2], [*scope, var], depth + 1)
        return var.text, typ, body

    def call(self, name, args, scope, depth):
        render = lambda arg: self.render(arg, scope, depth + 1)
        if name in _TYPES and not args:
            return _TYPES[name]
        if name in _RELATIONS and len(args) >= 2:
            left, right = args[-2:]
            if name == "Membership.mem":
                left, right = right, left
            domain_head, _ = _application(args[0])
            op = _RELATIONS[name]
            if name == "LE.le" and _constant(domain_head) in {"Finset", "Set"}:
                op = "⊆"
            return f"{render(left)} {op} {render(right)}"
        if name in _INFIX and len(args) >= 2:
            if name in {"HDiv.hDiv", "Div.div"} and _constant(args[0]) in {"Real", "Complex"}:
                self.conventions.add("Division on ℝ or ℂ has the formal value zero at zero denominator.")
            return f"({render(args[-2])} {_INFIX[name]} {render(args[-1])})"
        if name in {"And", "Or", "Iff"} and len(args) == 2:
            op = {"And": "and", "Or": "or", "Iff": "if and only if"}[name]
            return f"({render(args[0])}) {op} ({render(args[1])})"
        if name == "Not" and len(args) == 1:
            return f"it is false that {render(args[0])}"
        if name in {"Exists", "ExistsUnique"} and len(args) >= 2:
            var, typ, body = self.quantify(args[-1], scope, depth)
            prefix = "a unique" if name == "ExistsUnique" else "an element"
            return f"there exists {prefix} {var} in {typ} such that {body}"
        if name in {"OfNat.ofNat", "OfScientific.ofScientific"} and len(args) == 3:
            if name == "OfNat.ofNat" and args[1][0] == "nat":
                return render(args[1])
        if name in {"Neg.neg", "Inv.inv"} and len(args) >= 2:
            value = render(args[-1])
            return f"−({value})" if name == "Neg.neg" else f"the inverse of {value}"
        if name in {"Nat.cast", "Int.cast", "NatCast.natCast", "IntCast.intCast", "Rat.cast"} and len(args) >= 2:
            return f"{render(args[-1])} viewed in {render(args[0])}"
        if name == "Complex.ofReal" and args:
            return f"{render(args[-1])} viewed in ℂ"
        if name in {"DFunLike.coe", "CoeFun.coe"}:
            first = 4 if name == "DFunLike.coe" else 3
            if len(args) > first:
                function, *values = args[first:]
                if values:
                    return f"{render(function)}({self.arguments(values, scope, depth)})"
                return f"the map underlying {render(function)}"
        if name in {"Bool.true", "Bool.false"} and not args:
            return name.rsplit(".", 1)[-1]
        if name in {"Singleton.singleton", "Set.singleton"} and args:
            return "{" + render(args[-1]) + "}"
        if name == "Insert.insert" and len(args) >= 2:
            return f"{render(args[-1])} with {render(args[-2])} adjoined"
        if name in {"Finset.sum", "Finset.prod", "Finset.sup", "Finset.inf"} and len(args) >= 2:
            var, typ, body = self.quantify(args[-1], scope, depth)
            domain = args[-2]
            root, _ = _application(domain)
            restriction = typ if _constant(root) == "Finset.univ" else render(domain)
            operation = {"Finset.sum": "sum", "Finset.prod": "product", "Finset.sup": "supremum", "Finset.inf": "infimum"}[name]
            return f"the {operation} of {body} over {var} in {restriction}"
        if name == "tsum" and len(args) == 6:
            var, typ, body = self.quantify(args[-2], scope, depth)
            filter_head, _ = _application(args[-1])
            restriction = "" if _constant(filter_head) == "SummationFilter.unconditional" else f" along {render(args[-1])}"
            return f"the infinite sum of {body} over {var} in {typ}{restriction}"
        if name in {"ite", "dite"} and len(args) == 5:
            if name == "ite":
                return f"{render(args[-2])} if {render(args[1])} and {render(args[-1])} otherwise"
        if name in {"Finset.univ", "Set.univ"} and args:
            return f"all elements of {render(args[0])}"
        if name in {"EmptyCollection.emptyCollection", "List.nil"}:
            return "the empty collection"
        if name == "Prod.mk" and len(args) >= 2:
            return f"({render(args[-2])}, {render(args[-1])})"
        if name in {"Prod.fst", "Prod.snd"} and len(args) >= 2:
            index = 1 if name == "Prod.fst" else 2
            return f"component {index} of {render(args[-1])}"
        if name in _DOMAIN_HEADS:
            labels = {
                "Fin": "the finite indices of size", "ZMod": "the integers modulo",
                "Set": "sets over", "Finset": "finite sets over", "List": "lists over",
                "Prod": "the Cartesian product of", "Matrix": "matrices with row indices, column indices and entries in",
                "Filter": "filters on", "Subgroup": "subgroups of", "Equiv": "equivalences between",
                "Equiv.Perm": "permutations of",
                "Option": "optional elements of", "Sum": "the disjoint union of",
                "SimpleGraph": "simple graphs on", "Polynomial": "polynomials over",
                "Multiset": "multisets over", "Subtype": "elements satisfying a predicate in",
                "AddMonoidHom": "additive maps between",
            }
            return f"{labels[name]} {self.arguments(self.explicit(name, args), scope, depth)}"
        if name in _CLASSES:
            arguments = self.explicit(name, args)
            if len(arguments) == 1:
                return f"{render(arguments[0])} {_CLASSES[name]}"
        if name == "Filter.Tendsto" and len(args) >= 3:
            function, source, destination = args[-3:]
            return f"{render(function)} tends to {render(destination)} along {render(source)}"
        if name == "HasSum" and len(args) == 7:
            filter_head, _ = _application(args[-1])
            restriction = "" if _constant(filter_head) == "SummationFilter.unconditional" else f" along {render(args[-1])}"
            return f"the series of {render(args[-3])} sums to {render(args[-2])}{restriction}"
        if name == "Summable" and len(args) == 6:
            filter_head, _ = _application(args[-1])
            restriction = "" if _constant(filter_head) == "SummationFilter.unconditional" else f" along {render(args[-1])}"
            return f"the series of {render(args[-2])} is summable{restriction}"
        if name == "Relation.ReflTransGen" and len(args) == 4:
            return (
                f"{render(args[-1])} is reachable from {render(args[-2])} along a finite path "
                f"(including length zero) using {render(args[-3])} as its edge relation"
            )
        if name == "Real.sqrt":
            self.conventions.add("The real square root takes value zero on negative inputs.")
        if name == "Real.log":
            self.conventions.add("The formal real logarithm uses the absolute value of a nonzero input and takes value zero at zero.")
        label = self.label(name)
        if name.startswith(_PROJECT) and args and name not in self.heads:
            raise RenderError(f"missing elaborated argument metadata for {name}")
        values = self.explicit(name, args, infer_types=name in _FUNCTIONS)
        return f"{label}({self.arguments(values, scope, depth)})" if values else label

    def describe_type(self, expr, binder_metadata):
        scope, declarations = [], []
        self.reserved.update(name for name, _, _ in binder_metadata if _IDENTIFIER.fullmatch(name))
        index = 0
        while expr[0] == "pi":
            if index >= len(binder_metadata):
                raise RenderError("missing elaborated binder kinds")
            name, is_prop, is_inst = binder_metadata[index]
            sym = self.symbol(name, is_prop, is_inst)
            domain = self.render(expr[1], scope) if is_prop and not is_inst else self.domain(expr[1], scope)
            declarations.append((sym.text, domain, is_prop or is_inst, expr[1][0] == "sort"))
            expr = expr[2]
            scope.append(sym)
            index += 1
        if index != len(binder_metadata):
            raise RenderError("binder count disagrees with the verified theorem type")
        conclusion = self.render(expr, scope)
        opening = []
        for name, domain, is_assumption, is_sort in declarations:
            if is_assumption:
                witness = f", witnessed by {name}" if name in self.references else ""
                opening.append(f"Assume {domain}{witness}.")
            elif is_sort:
                opening.append(f"Let {name} be {'a proposition' if domain == 'propositions' else 'a type'}.")
            else:
                opening.append(f"Take {name} in {domain}.")
        return opening, conclusion


def _source_records(candidate, repo):
    archive = (Path(repo) / "original-lean-4.24").resolve()
    module = candidate["module"]
    if not module.startswith(_PROJECT) or "foundation" in module.lower():
        raise RenderError("candidate is outside the original MarkovScattering archive")
    expected = Path(*module.split(".")).with_suffix(".lean")
    source = (archive / expected).resolve()
    if Path(candidate["source"]) != expected or not source.is_relative_to(archive):
        raise RenderError("candidate source path does not match its archive module")
    try:
        data = source.read_bytes()
    except OSError as exc:
        raise RenderError(f"restore archive source {expected}") from exc
    if candidate.get("source_sha256") and hashlib.sha256(data).hexdigest() != candidate["source_sha256"]:
        raise RenderError("archive source differs from its indexed revision")
    text = data.decode()
    lines = text.splitlines()
    start = int(candidate.get("selection_start_line") or candidate["start_line"])
    end = int(candidate.get("end_line") or start)
    if not 1 <= start <= end <= len(lines):
        raise RenderError("refresh archive theorem coordinates")
    header = re.search(r"\b(?:theorem|lemma)\s+([\w.']+)", lines[start - 1])
    declaration = candidate["declaration"]
    if not header or not (header[1] == declaration or declaration.endswith("." + header[1])):
        raise RenderError("refresh archive theorem declaration coordinates")
    short = declaration.rsplit(".", 1)[-1]
    named_reuse = REUSE.get((module.rsplit(".", 1)[-1], short))
    command = " ".join(" ".join(lines[start - 1:end]).split())
    direct_library = re.fullmatch(
        r"\s*(?:by exact )?((?:Real|Complex|Nat|Int|Finset|List|Matrix|ZMod)\.[\w.']+)"
        r"(?: [^\W\d]\w*['′]*)*\s*", command.partition(":=")[2],
    )
    if reuse := named_reuse or (direct_library[1] if direct_library else None):
        raise RenderError(f"reuses Mathlib theorem {reuse} directly")
    prefix = "\n".join(lines[:start - 1])
    attached = re.search(
        r"(?ms)/--\s*((?:(?!-/).)+?)\s*-/\s*"
        r"(?:(?:@\[[^\n]*\]|set_option [^\n]+ in|omit [^\n]+ in)\s*)*\Z", prefix,
    )
    module_doc = re.search(r"(?ms)^/-!\s*(.*?)\s*-/", text)
    context = _complete_comment(re.sub(r"(?m)^#+[^\n]*\n", "", module_doc[1])) if module_doc else ""
    glossary = {}
    for doc, symbol in re.findall(
        r"(?ms)^/--\s*((?:(?!-/).)+?)\s*-/\s*"
        r"(?:(?:noncomputable|protected)\s+)?(?:def|abbrev|structure|inductive|class)\s+([\w.']+)",
        prefix,
    ):
        if description := _complete_comment(doc):
            glossary[symbol] = description if symbol not in glossary else ""
    return context, _complete_comment(attached[1]) if attached else "", glossary


def describe(candidate, repo, compiled):
    """Produce prose from the checked archive theorem signature and its source."""
    declaration = candidate["declaration"]
    if compiled.get("theorem_name") != declaration:
        raise RenderError(f"{declaration}: compiled name does not match original declaration")
    try:
        context, comment, glossary = _source_records(candidate, repo)
        signature = compiled.get("kernel_signature")
        if signature is None:
            raise RenderError("the verified kernel signature is missing")
        if isinstance(signature, str):
            signature = json.loads(signature)
        expr = signature[1]
        renderer = Renderer(compiled.get("head_binders", {}), glossary, candidate["module"])
        opening, conclusion = renderer.describe_type(expr, compiled.get("binder_metadata", ()))
    except (IndexError, KeyError, TypeError, UnicodeError, RecursionError, ValueError) as exc:
        raise RenderError(f"{declaration}: {exc}") from exc
    statement = " ".join([*opening, f"Then {conclusion}."]) if opening else f"The result is {conclusion}."
    meanings = [f"Source definition of {label} — {doc}"
                for label, doc in renderer.used.values() if doc]
    explanation = " ".join(s for s in (context, comment, *meanings, *sorted(renderer.conventions)) if s)
    if not explanation and renderer.used:
        labels = ", ".join(label for label, _ in renderer.used.values())
        explanation = f"The proposition uses the archive's mathematical definitions for {labels}."
    if not explanation:
        raise RenderError(f"{declaration}: add original-source context for this formula")
    return {
        "theorem_title": theorem_title(declaration.rsplit(".", 1)[-1]),
        "natural_language_statement": statement,
        "explanation": explanation,
    }
