import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset

/-! The token-allocation step in the graph cubeahedron construction.
The admission marks the pending Lean formalization of the fractional Hall criterion. -/
open scoped BigOperators

theorem MarkovScattering.Halohedron.fractionalTokenAllocation
    {n : ℕ} (tokens : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) (y : Fin n → ℝ)
    (hc : ∀ T ∈ tokens, 0 ≤ c T) (hy : ∀ i, 0 ≤ y i) :
    (∀ S : Finset (Fin n), (∑ T ∈ tokens.filter (fun T => T ⊆ S), c T) ≤ ∑ i ∈ S, y i) ↔
    ∃ alloc : Finset (Fin n) → Fin n → ℝ,
      (∀ T ∈ tokens, ∀ i, 0 ≤ alloc T i) ∧
      (∀ T ∈ tokens, ∀ i, i ∉ T → alloc T i = 0) ∧
      (∀ T ∈ tokens, ∑ i, alloc T i = c T) ∧
      (∀ i, (∑ T ∈ tokens, alloc T i) ≤ y i) := by sorry
