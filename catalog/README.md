# Research source catalog

The original Lean 4.24 library has its own toolchain file, Lake configuration and dependency lockfile in [original-lean-4.24](../original-lean-4.24/). From that directory run `lake exe cache get` and `lake --wfail build`. The repository root builds the separate Lean 4.33.1 selection used for Prove2Me. The inventory gives SHA-256 hashes for the original sources. The theorem queue records candidate names and source ranges. The four-project review catalog records filenames of written arguments and computations. Those entries include exploratory results, failed attempts and cross-checks.

* [Original source hashes](lean-source.tsv)
* [Theorem review queue](theorem_review_queue.tsv.gz)
* [Four-project research inventory](review-candidates.tsv.gz)
