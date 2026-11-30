# Prove2Me source packages

Each compressed JSON file contains the Lean source for the published definition modules, the target statements, and the separate proof files. File order follows project dependencies. The statements contain the platform’s standard placeholder. A solution must prove the same type separately. Official verdicts and the pinned Mathlib revision are in the [public verification catalog](../../catalog/prove2me.md).

* [Planar cubic scattering](planar-scattering.json.gz) contains the first-return construction and the independently defined amplitude for all external multiplicities of at least four.
* [Kinematic geometry](planar-geometry.json.gz) adds the affine section and its injectivity using the planar definition modules.
* [Calibrated scattering](calibrated-scattering.json.gz) contains the shared-site reconstruction, individual ordered-tree prediction and regulated coefficient theorems.
* [Joint electron and photon measurement](electron-photon.json.gz) contains the source of the [accepted Wilson–Maxwell limit theorem](https://prove2.me/theorems/6dfe245f-7e6d-5f19-9a6d-f3a7362d3c2b) and its support. Six whole modules are supplied by the calibrated-scattering package.

With the platform’s definition and theorem modules on the Lean search path, each solution is a standalone file with a top-level theorem named `solution`. For the original project with ordinary Lean imports, see the [complete original source tree](../../original-lean-4.24/).

## Resuming a checked proof submission

The [positive-interior proof](interior/solution.lean) uses the public planar definitions to characterize exactly when positive-probability paths connect every pair of word states.

Once a proof has passed the target Lean environment and its dependencies are public, the following command submits that theorem from its uncompressed JSON release bundle. The receipts directory persists the publication job, theorem ID and proof verdict. Repeating the command with the same inputs resumes the recorded job. A dropped response during a write is flagged for reconciliation to prevent duplicate posts. The client reads the credential from `PROVE2ME_API_KEY` or the user’s Prove2Me workspace.

~~~sh
python3 tools/prove2me/submit_checked.py release/payloads.json Qualified.theoremName --receipts release-receipts
~~~
