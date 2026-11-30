"""Regression checks using representative types from the original Lean archive."""

import csv
import gzip
from pathlib import Path
import unittest

from archive_math_text import RenderError, Renderer, describe


REPO = Path(__file__).resolve().parents[2]


def const(name):
    return ["const", chr(96) + name, []]


def bvar(index):
    return ["bvar", index]


def app(function, *arguments):
    node = const(function) if isinstance(function, str) else function
    for arg in arguments:
        node = ["app", node, arg]
    return node


def pi(domain, body):
    return ["pi", domain, body, "Lean.BinderInfo.default"]


def lambda_(domain, body):
    return ["lambda", domain, body, "Lean.BinderInfo.default"]


def nat(n):
    return ["nat", n]


class ArchiveMathTextTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with gzip.open(REPO / "catalog/mission-candidates.tsv.gz", "rt") as stream:
            cls.candidates = {row["declaration"]: row for row in csv.DictReader(stream, delimiter="\t")}

    def test_original_component_subset_preserves_hypothesis_and_set_inclusion(self):
        name = "MarkovScattering.component_subset"
        components = "MarkovScattering.components"
        # This is the elaborated shape of the finite graph component theorem.
        # Type and term arguments preserve their original de Bruijn order.
        fset = lambda index: app("Finset", bvar(index))
        part = app(components, bvar(4), bvar(3), bvar(2), bvar(1))
        member = app("Membership.mem", fset(4), app("Finset", fset(4)),
                     const("Membership.inst"), part, bvar(0))
        conclusion = app("LE.le", fset(5), const("Finset.instLE"), bvar(1), bvar(2))
        expr = pi(["sort", "Lean.Level.succ Lean.Level.zero"],
                  pi(app("SimpleGraph", bvar(0)), pi(app("DecidableEq", bvar(1)),
                     pi(fset(2), pi(fset(3), pi(member, conclusion))))))
        compiled = {
            "theorem_name": name,
            "kernel_signature": [[], expr, None, ""],
            "binder_metadata": [
                ["V", False, False], ["G", False, False], ["inst", False, True],
                ["S", False, False], ["A", False, False], ["hA", True, False],
            ],
            "head_binders": {components: ["implicit", "explicit", "instance", "explicit"]},
        }
        answer = describe(self.candidates[name], REPO, compiled)
        self.assertIn("Let V be a type.", answer["natural_language_statement"])
        self.assertIn("Assume A ∈ components(V, G, S).", answer["natural_language_statement"])
        self.assertIn("Then A ⊆ S.", answer["natural_language_statement"])
        self.assertIn("connected components of the graph induced", answer["explanation"])

    def test_quantified_bound_keeps_predicate_and_sum_scope(self):
        real = const("Real")
        zero = app("OfNat.ofNat", real, nat(0), const("Real.instOfNat"))
        fn = pi(const("Nat"), real)
        nonnegative = pi(const("Nat"), app("LE.le", real, const("Real.instLE"), zero, app(bvar(1), bvar(0))))
        finite_domain = app("Finset.range", nat(2))
        total = app("Finset.sum", const("Nat"), real, const("Real.instAdd"), finite_domain,
                    lambda_(const("Nat"), app(bvar(2), bvar(0))))
        expr = pi(fn, pi(nonnegative, app("LE.le", real, const("Real.instLE"), zero, total)))
        renderer = Renderer({}, {}, "MarkovScattering")
        opening, conclusion = renderer.describe_type(expr, [("w", False, False), ("hw", True, False)])
        self.assertIn("Assume for every", opening[-1])
        self.assertIn("0 ≤ w(", opening[-1])
        self.assertIn("0 ≤ the sum of w(", conclusion)
        self.assertIn("initial segment of natural numbers(2)", conclusion)

    def test_direct_mathlib_alias_cannot_bypass_review(self):
        name = "MarkovScattering.BeamNormalAsymmetry.sin_pos"
        with self.assertRaisesRegex(RenderError, "reuses Mathlib theorem"):
            describe(self.candidates[name], REPO, {"theorem_name": name})


if __name__ == "__main__":
    unittest.main()
