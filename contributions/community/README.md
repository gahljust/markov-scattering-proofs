# Proofs on existing community cards

These Lean files use the definitions in the target Prove2Me environment. Their declarations are named `solution` so that each file can be checked against its own card.

* [Lorentz invariance of timelike and null directions](https://prove2.me/theorems/6e92cc62-d11d-5667-862d-5ae74c34a725). The proof rewrites the mission’s Minkowski form as a matrix quadratic form. [Solution](CausalTypeInvariance.lean)
* [Four-momentum normalization](https://prove2.me/theorems/3708a7d0-9a6d-5d01-a788-c87b6ba82840). The coefficient in the mission’s four-velocity exactly cancels the subluminal speed factor. [Solution](MassEnergy.lean)
* [Santos diagonal symmetry](https://prove2.me/theorems/81c34601-b19a-4c9b-a5ca-78b25d7b8b26). The stronger existing TypesMeet theorem includes the witnesses the weaker statement requires. [Solution and original contributor attribution](SantosDiagonalSymmetry.lean)

The relativity proofs address continuum definitions shared with the stochastic mass-shell work. Each proof can be checked independently of the stochastic model.

In the [Optimal Port-based Teleportation mission](https://prove2.me/missions/dead9b4e-e0df-412d-8ea7-f119e447855d), [Theorem 23](https://prove2.me/theorems/7dbe5496-5863-44c1-89ed-4ff9b8f5bc61) identifies the physical matrix with a Young-diagram incidence Gram matrix. [Our finite counting proof](YoungIncidenceGram.lean) counted removable corners and shared predecessors. Its acceptance also completed [Corollary 24](https://prove2.me/submissions/2f019689-4cf5-475a-919a-6b62868110e0) via the [previously submitted reduction](TeleportGramReduction.lean). The [stronger positivity statement](https://prove2.me/theorems/6e438dfb-2095-4b1f-bcdb-bfbc994330aa) covers all positive row bounds and particle counts. [Proof](YoungTeleportPSD.lean)

The [Kolmogorov criterion mission](https://prove2.me/missions/0df9a008-7e69-488d-b228-9e6c3e5478a9) includes the [detailed balance and cycle-products theorem](https://prove2.me/theorems/9e651987-4401-4502-b1c8-6432c5ff25d3) has an accepted [closed-word proof](KolmogorovCycle.lean). Multiplying the edge balances around a cycle cancels the stationary weights.

The [induced-expander mission](https://prove2.me/missions/3357ccf4-e9ba-455c-b1a5-886e7d45dfc2) includes the [Kac trace-cost lemma](https://prove2.me/theorems/60df51c0-b0eb-4ed9-94df-90c1c29a878d). The local [tail and cylinder identities](KacTraceCostHelpers.lean) and [conditional reduction](KacTraceCostReduction.lean) identify the remaining steps: matching the graph path law to the weighted Kac identity and proving the restart relation for successive visits, with the required trace symmetry. The mission theorem remains open. [Other reviewed physics cards](related-open-cards.md)
