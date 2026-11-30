# Finite moment region

Source: `MarkovScattering/ReturnMomentRegion.lean` in this repository, derived from the interval moment construction in the private markov-scattering note `proofs/TRACE-ACTION-MOMENT-GEOMETRY.md`. The source contains two independently proved declarations, published as separate cards. This is a classical finite probability theorem; the project-specific Markov spectral reweighting, canonical form, and reversible-star realization are not proved here.

1. `ReturnMomentRegion.moment_bounds`: for finitely many nonnegative normalized weights supported in `[a,b]`, their mean and second moment satisfy `a ≤ x ≤ b` and `x² ≤ y ≤ (a+b)x − ab`. The proof sums nonnegative variance and endpoint products.
2. `ReturnMomentRegion.three_atom_realization`: if `a < b` and those inequalities hold, nonnegative weights at `a`, `x`, `b` sum to one and realize both moments. It treats endpoints separately and uses the normalized vertical position in the interior.

The platform checked both proofs independently. The inequalities and their three-atom realization belong to classical moment theory.

Validation: Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `lake env lean --trust=0 MarkovScattering/ReturnMomentRegion.lean`; passed locally with one style warning. No `sorry` or axioms were introduced.

[Published bounds](https://prove2.me/theorems/f021418b-3bd5-55c4-830d-4797e900d08c) · [Published realization](https://prove2.me/theorems/f85641e2-40e1-46b7-b9c2-eb17143bbf07)
