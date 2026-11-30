import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Orderings and cut momentum in two-line photon exchange

The two order sums on distinguishable matter lines can be regrouped by
relative order. The ordered contribution can include all propagators, the
polarization contraction, and spinor numerators. The reduction to a sum over
relative orders applies to a relabeling-invariant evaluation of the
integrand, such as an integral for which the simultaneous change of loop
variables is justified.

For cut momentum, the labels occurring on both sides of the two matter
prefixes cancel. The signed sum of the labels crossing between prefixes
supplies the missing momentum.
-/

namespace MarkovScattering.PhotonExchangeOrders

open scoped BigOperators Nat

variable {K G : Type*}

/-- Regroup the independent order sum by the relative order `a⁻¹ * b`. -/
theorem sum_order_pairs_by_relative_order [Group G] [Fintype G] [AddCommMonoid K]
    (F : G → G → K) :
    (∑ a, ∑ b, F a b) = ∑ r, ∑ a, F a (a * r) := by
  classical
  calc
    (∑ a, ∑ b, F a b) = ∑ a, ∑ r, F a (a * r) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Fintype.sum_equiv (Equiv.mulLeft a).symm _ _ (by
        intro b
        simp)
    _ = ∑ r, ∑ a, F a (a * r) := Finset.sum_comm

/-- The bilinear contraction of the two permuted line kernels is a sum over
a relative order and a common relabeling, with the original photon propagators
and factorial normalization. This is a pointwise identity of integrands. -/
theorem exchange_integrand_eq_relabel_sum [Field K] {n : ℕ}
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (contract : U →ₗ[K] V →ₗ[K] W)
    (lineA : Equiv.Perm (Fin n) → U) (lineB : Equiv.Perm (Fin n) → V)
    (photon : Fin n → K) :
    ((n ! : K)⁻¹ * ∏ i, (photon i)⁻¹) • contract (∑ a, lineA a) (∑ b, lineB b) =
      ((n ! : K)⁻¹ * ∏ i, (photon i)⁻¹) •
        ∑ r, ∑ a, contract (lineA a) (lineB (a * r)) := by
  congr 1
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]
  exact sum_order_pairs_by_relative_order fun a b => contract (lineA a) (lineB b)

/-- Photon relabeling leaves a factorial-normalized sum of explicit relative
orders after any evaluation for which simultaneous relabeling preserves each
ordered contribution. The hypothesis only concerns a contribution evaluated
after a change of labels. -/
theorem normalized_exchange_sum_eq_relative_orders [Field K] [CharZero K]
    {n : ℕ} (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → K)
    (relabel : ∀ g a b, F (g * a) (g * b) = F a b) :
    (∑ a, ∑ b, F a b) / (n ! : K) = ∑ r, F 1 r := by
  classical
  have h (a r : Equiv.Perm (Fin n)) : F a (a * r) = F 1 r := by
    simpa only [mul_one] using relabel a 1 r
  rw [sum_order_pairs_by_relative_order]
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- At three exchanged photons the 36 labeled pairs are counted as six
relative orders by the factor `1/6` in a relabeling-invariant evaluation. -/
theorem three_photon_exchange_six_orders [Field K] [CharZero K]
    (F : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → K)
    (relabel : ∀ g a b, F (g * a) (g * b) = F a b) :
    (∑ a, ∑ b, F a b) / 6 = ∑ r, F 1 r := by
  simpa [Nat.factorial] using normalized_exchange_sum_eq_relative_orders F relabel

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

/-- For disjoint photon sets `S,T`, the line invariant on `S ∪ T` equals
the invariant on `S` plus the change in squared momentum from emitting `T`
at the intermediate momentum. When the first term vanishes on a matter
cut, the second is the shifted lower-line denominator. -/
theorem union_slack_eq_cut_slack_add_shifted_slack [AddCommGroup K]
    (momentumSq : V → K) (q : ι → V) (p : V) (massSq : K)
    (S T : Finset ι) (hST : Disjoint S T) :
    momentumSq (p - ∑ i ∈ S ∪ T, q i) - massSq =
      (momentumSq (p - ∑ i ∈ S, q i) - massSq) +
        (momentumSq ((p - ∑ i ∈ S, q i) - ∑ i ∈ T, q i) -
          momentumSq (p - ∑ i ∈ S, q i)) := by
  rw [Finset.sum_union hST, sub_add_eq_sub_sub]
  abel

/-- At any pair of matter cuts, the intermediate momenta sum with the signed
momentum of photons crossing the cut to the total incoming momentum. The
`A \ B` labels flow from line A to line B, and the `B \ A` labels flow
in the opposite direction. -/
theorem two_line_cut_momentum (q : ι → V) (pA pB : V) (A B : Finset ι) :
    (pA - ∑ i ∈ A, q i) + (pB + ∑ i ∈ B, q i) +
      ((∑ i ∈ A \ B, q i) - ∑ i ∈ B \ A, q i) = pA + pB := by
  have split (S T : Finset ι) :
      (∑ i ∈ S \ T, q i) + (∑ i ∈ S ∩ T, q i) = ∑ i ∈ S, q i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hsumA := split A B
  have hsumB := split B A
  rw [← hsumA, ← hsumB, Finset.inter_comm B A]
  abel

/-- A cut with one crossing photon and common prefix `S` has signed crossing
momentum `q c`. The three-photon case has `ι = Fin 3` and singleton `S`. -/
theorem one_crossing_photon_cut_momentum (q : ι → V) (pA pB : V) (S : Finset ι)
    (c : ι) (hc : c ∉ S) :
    (pA - ∑ i ∈ insert c S, q i) + (pB + ∑ i ∈ S, q i) + q c = pA + pB := by
  rw [Finset.sum_insert hc]
  abel

end MarkovScattering.PhotonExchangeOrders
