"""Index the reviewed four-project file inventory by mathematical program for triage."""
import csv
import gzip
import io
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
RULES = (
    ("cheb", ("chebyshev", "morrow", "positive-geometry-step", "adjoint")),
    ("radiation", ("soft-photon", "soft/", "pencil/", "radiation", "brems", "soft-zero")),
    ("moller", ("moller", "møller", "beam-normal", "beam_normal", "an-anatomy", "an-helicity", "mott", "fourlegbridge")),
    ("halo", ("halohedron", "cubeahedr")),
    ("exchange", ("photon-exchange", "photon_exchange", "qed-line-geometry", "matter-line")),
    ("sewing", ("sewing", "klt", "ward", "factorization", "ring-gluing", "glued-box", "residue", "scattering-form")),
    ("loops", ("loop", "bubble", "coulomb", "ladder", "integrand", "sixpoint", "six-point", "short-distance-box", "cusp", "threshold", "renormal", "matroid")),
    ("spacetime", ("spacetime", "minkowski", "lorentz", "space-time", "telegraph", "velocity-jump", "null-cone")),
    ("particles", ("particle", "species", "charge", "flavor", "flavour", "higgs", "fermion", "electroweak", "spin", "weyl", "mass", "gauge", "chiral", "weak-line", "scalar-matter", "internal-algebra", "internal_algebra", "octet", "mixing", "force")),
    ("return", ("moment", "spectrum", "four-reading", "positive-readout", "positive_readout", "spectral")),
    ("planar", ("associahed", "planar", "tree", "polytope", "amplitude", "abhy")),
    ("excursion", ("trace", "clock", "agent", "consensus", "network", "observ", "headset", "one-object", "cat-", "cat_", "urn", "walk", "lumpab", "belief", "intervention", "excursion", "return", "markov")),
)

def route(project, path):
    path = path.lower()
    for group, keys in RULES:
        if any(key in path for key in keys):
            return group
    if project == "moller-positive-geometry":
        return "radiation"
    if project == "moller-transverse-radiation":
        return "moller"
    return "support-or-unassigned"

def main():
    with gzip.open(HERE / "review-candidates.tsv.gz", "rt") as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    assert len({(r["project"], r["relative_path"]) for r in records}) == len(records)
    counts = Counter()
    with (HERE / "research-routes.tsv.gz").open("wb") as raw:
        with gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as gz:
            with io.TextIOWrapper(gz, encoding="utf-8", newline="") as dest:
                writer = csv.DictWriter(dest, fieldnames=[*records[0], "suggested_program"], delimiter="\t", lineterminator="\n")
                writer.writeheader()
                for record in records:
                    group = route(record["project"], record["relative_path"])
                    counts[group] += 1
                    writer.writerow({**record, "suggested_program": group})
    print(len(records), "indexed records", dict(sorted(counts.items())))

if __name__ == "__main__":
    main()
