# Lean 4.33.1 compatibility work

The [baseline inventory](../catalog/mission-inventory.md) covers 353 original Lean 4.24 modules. Its untouched 4.33.1 sweep recorded 104 pass, 19 direct source errors and 230 blocked by project imports. This directory holds experimental source-only patches, not a complete port or a hosted acceptance. The [most recent full port sweep](port-status.tsv) recorded 221 pass, 27 direct source errors, one missing target module and 104 blocked. It is a historical snapshot: subsequent individual fixes have not been propagated in a new full sweep, so individual statuses can be stale. In particular, the old Mathlib `LinearAlgebra.Matrix.Spectrum` import moved to `Analysis.Matrix.Spectrum`; a separate port is addressing that dependency. Other residual errors include instance and simplifier changes in the particle, loop, geometry and spacetime modules. Read the TSV's first error and upstream blockers, not just these aggregate counts.

## ParticleRootMassPhotonJoint

`particle-root-mass-photon-joint.patch` is a minimal patch against the 4.24 source snapshot identified by `particle-root-mass-photon-joint.manifest.json`. It contains seven changed files in the 56-module transitive closure. Every original source hash and the corresponding patched source hash is recorded in the manifest. The target and its closure were built topologically with Lean 4.33.1 `--trust=0` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`: the final previously blocked branches were compiled individually in dependency order, culminating in the target. The same theorem passed an isolated replay of 22 new and six shared native source bundles, including type matching and an axiom audit. Prove2Me also [accepted the independent proof](https://prove2.me/submissions/2d6fb1ec-234f-4b33-a9a8-d60bd3071a13). The ordinary source port issues deprecation and style warnings. The patch changes imports, elaboration settings and proofs. The unpatched original remains available for source comparison.

The scripts below expect a copy of the **original 4.24 source tree** and an isolated 4.33.1 Lake project whose `.lake/packages` contains the pinned Mathlib cache. They do not fetch or alter packages. Set the paths to your own locations; use a fresh output directory. Applying the patch to a copy avoids changing the original.

```sh
SOURCE_COPY=/path/to/scratch-source-copy
TARGET_LAKE=/path/to/pinned-target-lake-project
LEAN_TOOLCHAIN=/path/to/lean-4.33.1
OUTPUT=/path/to/empty-build-directory
patch -d "$SOURCE_COPY" -p1 < compatibility/particle-root-mass-photon-joint.patch
python3 compatibility/verify-closure.py "$SOURCE_COPY" "$TARGET_LAKE" "$LEAN_TOOLCHAIN" \
  MarkovScattering.ParticleRootMassPhotonJoint "$OUTPUT"
```

`verify-closure.py` refuses a nonempty output directory and builds the original dependency graph in rank order, refusing a downstream build when an upstream module fails. It reports each failed module and final pass count. Check the manifest hashes before applying the patch; `export-patch.py` validates original hashes when generating it. The full-library work-in-progress diff `lean-4.33.1-progress.patch` is broader and includes changes that have not all passed a subsequent sweep; it must not be presented as a verified full-library port. `sweep-patched.py` is an incremental scratch driver and does not modify the baseline TSV. `check-module.py` takes its scratch, target Lake project and toolchain from `MARKOV_PORT_SCRATCH`, `MARKOV_PORT_CACHE`, and `MARKOV_PORT_TOOLCHAIN` respectively.
