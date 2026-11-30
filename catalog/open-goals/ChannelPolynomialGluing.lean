import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Statement for formalization. Its written proof is in geometry-sewing.md.
The single admission marks the project's proposed Lean goal. -/
open scoped BigOperators

theorem MarkovScattering.Sewing.pairwise_channel_compatibility
    {K : Type*} [Field K] {d m : ℕ} (hm : 3 ≤ m)
    (normal : Fin m → Fin d → K)
    (hind : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → ∀ u v w : K,
      (∀ r, u * normal i r + v * normal j r + w * normal k r = 0) →
      u = 0 ∧ v = 0 ∧ w = 0)
    (g : Fin m → MvPolynomial (Fin d) K) :
    let L : Fin m → MvPolynomial (Fin d) K :=
      fun i => ∑ r, MvPolynomial.C (normal i r) * MvPolynomial.X r
    (∃ F, ∀ i, L i ∣ F - g i) ↔
    ∀ i j, ∃ U V, g i - g j = L i * U + L j * V := by sorry
