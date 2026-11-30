import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-! Finite subset locality for an observation with bounded interaction order. -/

namespace MarkovScattering.TraceObservationLocality

open scoped BigOperators

variable {α G : Type*}

/-- The sum of the interactions supported by a set up to the specified order. -/
def boundedSubsetSum [AddCommMonoid G] (order : ℕ) (coeff : Finset α → G)
    (S : Finset α) : G :=
  ∑ T ∈ S.powerset.filter (fun T => T.card ≤ order), coeff T

/-- Vanishing on the small subsets of a fixed support forces their coefficients to vanish. -/
theorem coefficients_eq_zero [AddCommMonoid G] {order : ℕ} {coeff : Finset α → G}
    {support : Finset α}
    (small : ∀ S ⊆ support, S.card ≤ order → boundedSubsetSum order coeff S = 0) :
    ∀ S ⊆ support, S.card ≤ order → coeff S = 0 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hSupport hOrder
    have hSelf : S ∈ S.powerset.filter (fun T => T.card ≤ order) := by
      simp [hOrder]
    have hSum : boundedSubsetSum order coeff S = coeff S := by
      unfold boundedSubsetSum
      apply Finset.sum_eq_single_of_mem S hSelf
      intro T hT hNe
      obtain ⟨hPow, hTOrder⟩ := Finset.mem_filter.mp hT
      have hSub := Finset.mem_powerset.mp hPow
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, hNe⟩) (hSub.trans hSupport) hTOrder
    exact hSum.symm.trans (small S hSupport hOrder)

/-- Every larger subset of the same support also has zero sum. -/
theorem all_eq_zero_of_small [AddCommMonoid G] {order : ℕ} {coeff : Finset α → G}
    {support : Finset α}
    (small : ∀ S ⊆ support, S.card ≤ order → boundedSubsetSum order coeff S = 0) :
    ∀ S ⊆ support, boundedSubsetSum order coeff S = 0 := by
  intro S hSupport
  unfold boundedSubsetSum
  apply Finset.sum_eq_zero
  intro T hT
  obtain ⟨hPow, hOrder⟩ := Finset.mem_filter.mp hT
  exact coefficients_eq_zero small T ((Finset.mem_powerset.mp hPow).trans hSupport) hOrder

/-- Two bounded subset sums agree throughout the support if their small subsets agree. -/
theorem all_eq_of_small [AddCommGroup G] {order : ℕ} {c d : Finset α → G}
    {support : Finset α}
    (small : ∀ S ⊆ support, S.card ≤ order →
      boundedSubsetSum order c S = boundedSubsetSum order d S) :
    ∀ S ⊆ support, boundedSubsetSum order c S = boundedSubsetSum order d S := by
  have difference (S : Finset α) :
      boundedSubsetSum order (fun T => c T - d T) S =
        boundedSubsetSum order c S - boundedSubsetSum order d S := by
    simp only [boundedSubsetSum, Finset.sum_sub_distrib]
  have smallDifference : ∀ S ⊆ support, S.card ≤ order →
      boundedSubsetSum order (fun T => c T - d T) S = 0 := by
    intro S hSupport hOrder
    rw [difference, small S hSupport hOrder, sub_self]
  intro S hSupport
  apply sub_eq_zero.mp
  rw [← difference]
  exact all_eq_zero_of_small smallDifference S hSupport

/-- With fixed retained labels, only the additional labels count toward the order bound. -/
theorem agree_on_anchored_extensions [DecidableEq α] [AddCommGroup G] {order : ℕ}
    {anchor support : Finset α} {f g c d : Finset α → G}
    (expandF : ∀ S ⊆ support, f (anchor ∪ S) = boundedSubsetSum order c S)
    (expandG : ∀ S ⊆ support, g (anchor ∪ S) = boundedSubsetSum order d S)
    (small : ∀ S ⊆ support, S.card ≤ order → f (anchor ∪ S) = g (anchor ∪ S)) :
    ∀ S ⊆ support, f (anchor ∪ S) = g (anchor ∪ S) := by
  have smallSums : ∀ S ⊆ support, S.card ≤ order →
      boundedSubsetSum order c S = boundedSubsetSum order d S := by
    intro S hSupport hOrder
    rw [← expandF S hSupport, ← expandG S hSupport]
    exact small S hSupport hOrder
  intro S hSupport
  rw [expandF S hSupport, expandG S hSupport]
  exact all_eq_of_small smallSums S hSupport

end MarkovScattering.TraceObservationLocality
