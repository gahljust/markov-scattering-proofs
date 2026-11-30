"""Check the small path baseline, headline fixture, and staged module hash."""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path

from count_state import count_rows, finite_expectation, next_row, posterior_variance


def squared_row(row):
    return sum(value * value for value in row)


def enumerate_histories(colors, updates):
    """Independently evaluate every individual history against the urn recursion."""
    masses = Counter()
    weighted_square = Fraction()
    for history in product(range(colors), repeat=updates):
        counts = [0] * colors
        chance = Fraction(1)
        for step, label in enumerate(history):
            chance *= Fraction(counts[label] + 1, step + colors)
            counts[label] += 1
        masses[tuple(counts)] += chance
        weighted_square += chance * sum(
            Fraction(count + 1, updates + colors) ** 2 for count in counts
        )
    return masses, weighted_square


def verify_hashes(research_root):
    package = Path(__file__).resolve().parent
    manifest = json.loads((package / "source-manifest.json").read_text())
    staged = manifest["release_module"]
    assert hashlib.sha256((package / staged["path"]).read_bytes()).hexdigest() == staged["sha256"]
    if research_root is not None:
        source = manifest["research_source"]
        assert hashlib.sha256((research_root / source["path"]).read_bytes()).hexdigest() == source["sha256"]


def verify():
    distribution, slow_result = enumerate_histories(3, 4)
    assert len(distribution) == 15
    assert set(distribution.values()) == {Fraction(1, 15)}
    assert set(distribution) == set(count_rows(3, 4))
    assert slow_result == finite_expectation(squared_row, 3, 4) == Fraction(3, 7)
    print("Small reference: 81 histories, 15 count states, exact expectation 3/7.")

    visits = 0

    def count_and_evaluate(row):
        nonlocal visits
        visits += 1
        return squared_row(row)

    headline = finite_expectation(count_and_evaluate, 6, 8)
    assert visits == 1287
    assert 6**8 == 1679616
    assert headline == Fraction(23, 98)
    assert Fraction(2, 7) - headline == posterior_variance(6, 8)
    assert next_row((0, 0, 0)) == (Fraction(1, 3),) * 3
    assert finite_expectation(squared_row, 3, 0) == Fraction(1, 3)
    print("Headline: 1,287 callback evaluations; 1,679,616 histories in full enumeration.")
    print("Headline exact expectation: 23/98.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--research-root", type=Path, help="also check the original ward_urn.py hash")
    args = parser.parse_args()
    verify_hashes(args.research_root)
    verify()


if __name__ == "__main__":
    main()
