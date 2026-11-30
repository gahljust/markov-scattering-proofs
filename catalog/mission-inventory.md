# Source inventory and compatibility sweep

`mission-modules.tsv` covers all 353 original Lean modules and their pinned 4.24 source hashes, dependency ranks and candidate counts. `mission-candidates.tsv.gz` maps all 2,658 source-identifier-matched public theorem candidates to one preliminary mission family, retaining declaration names, hashes and source coordinates. These rows are candidates, not 2,658 independently validated or novel contributions. The graph extraction also recorded 85 generated structure projections and four unresolved selections; those 89 are intentionally excluded from the candidate count. The umbrella module has no declarations and is not counted among the 353.

The assignment is a deterministic module-name heuristic in `build-mission-manifest.py`, not mathematical review: one module may span families and unmatched names default to planar/trace. Review the statement, imports, attribution, scope and release status before using any row. Family labels are planar/trace, observation/moments, particles, spacetime, loops/gauge and Møller. The underlying source inventory and graph use Lean 4.24; the complete original sources are in [original-lean-4.24](../original-lean-4.24/).

`compatibility-4331.tsv` reports the completed isolated topological compile with Lean 4.33.1 `--trust=0` and Mathlib 0df444a. It records **104 pass, 19 source errors, and 230 blocked by project dependencies**. After an initial partial-cache run, 3,640 official cache artifacts were fetched into a separate scratch clone and the full sweep was restarted. `pass` means that module compiled in this run, `source-error` gives the first compiler error, `missing-external-dependency` indicates an unavailable cached imported object, `missing-target-module` indicates a Mathlib module absent at the target revision, `blocked-project-dependency` names upstream modules not compiled successfully, and `timeout` is a 180-second limit. None of the last three statuses occurred as a direct result in the final run; 230 downstream modules were not individually judged compatible or incompatible. Errors may be cascading and a pass is not an official Prove2Me acceptance. No original source was changed. The reproducible driver `sweep-compatibility.py` verifies every source hash and writes build outputs and per-module logs only to its specified scratch directory. The external cache is read, not rewritten by the sweep.

Reproduction requires the original source tree, the pinned target toolchain and a populated target package cache. From this repository:

```sh
python3 catalog/build-mission-manifest.py
python3 catalog/sweep-compatibility.py /tmp/markov-4331-sweep /path/to/lean-4.33.1 /path/to/target-lake-project
```
