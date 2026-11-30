"""Regression checks for the published Lean solution scope."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from archive_port import ORACLE, PortError, Porter, keep_context


class ArchivePortScopeTest(unittest.TestCase):
    def test_preserves_named_and_unnamed_end_commands(self):
        for text, name in ((b"end Outer.Inner", "Outer.Inner"), (b"end", None)):
            with self.subTest(text=text):
                command = {"kind": "Lean.Parser.Command.end", "name": name}
                self.assertTrue(keep_context(command, text))

    @unittest.skipUnless(os.environ.get("ARCHIVE_LEAN_BIN"), "requires the pinned Lean executable")
    def test_replay_imports_only_a_root_solution(self):
        lean = Path(os.environ["ARCHIVE_LEAN_BIN"])
        if lean.is_dir():
            lean /= "lean"
        with TemporaryDirectory() as directory:
            porter = Porter.__new__(Porter)
            porter.root = porter.host = Path(directory)
            porter.lean, porter.paths = lean.resolve(), []
            oracle = porter.root / "Oracle.lean"
            oracle.write_text(ORACLE)
            fixture = porter.root / "Fixture.lean"
            fixture.write_text("""import Lean
namespace Explicit.Named
section
end
end Explicit.Named
namespace Implicit.Nested
section
private theorem _root_.archivePortProof : True := True.intro
""")
            raw = porter.run(["--run", oracle, fixture])
            closures = json.loads(raw.splitlines()[-1])["closures"]
            self.assertEqual(closures, ["end", "end Nested", "end Implicit"])
            wrapper = "theorem solution : True := archivePortProof\n"
            unclosed = fixture.read_text() + wrapper
            with self.assertRaisesRegex(PortError, "solution"):
                porter.replay_solution(unclosed, "True")
            closed = fixture.read_text() + "\n".join(closures) + "\n" + wrapper
            self.assertEqual(porter.replay_solution(closed, "True")["type"], "True")


if __name__ == "__main__":
    unittest.main()
