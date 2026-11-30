import Mathlib.Data.ENat.Lattice
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring

/-!
Auxiliary lemmas for the existing induced-expander trace-cost proposition.
The path-law cylinder bridge and stopped-walk recurrence are still inputs.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace ExpanderTraceCost

private theorem count_tails (n : ℕ∞) :
    (∑' t : ℕ, if (t : ℕ∞) < n then (1 : ℝ≥0∞) else 0) = n.toENNReal := by
  induction n using ENat.recTopCoe with
  | top =>
    simp
  | coe n =>
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range n)]
    · apply Eq.trans (Finset.sum_congr rfl ?_) (by simp : (∑ _ ∈ Finset.range n, (1 : ℝ≥0∞)) = n)
      intro t ht
      simp [(Finset.mem_range.mp ht)]
    · intro t ht
      have hn : ¬ t < n := fun h => ht (Finset.mem_range.mpr h)
      simp [hn]

/-- Extended mean elapsed time is the sum of its measurable survival tails.
The identity includes never-hit paths whose elapsed time is infinite. -/
theorem elapsed_mean_eq_tail_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (τ : Ω → ℕ∞)
    (hmeas : ∀ t : ℕ, MeasurableSet {w | (t : ℕ∞) < τ w}) :
    (∫⁻ w, (τ w).toENNReal ∂μ) = ∑' t : ℕ, μ {w | (t : ℕ∞) < τ w} := by
  let f (t : ℕ) := {w | (t : ℕ∞) < τ w}.indicator (fun _ => (1 : ℝ≥0∞))
  calc
    _ = ∫⁻ w, ∑' t, f t w ∂μ := by
      apply lintegral_congr
      intro w
      rw [← count_tails (τ w)]
      apply tsum_congr
      intro t
      by_cases h : (t : ℕ∞) < τ w <;> simp [f, h]
    _ = ∑' t, ∫⁻ w, f t w ∂μ :=
      lintegral_tsum (fun t => (measurable_const.indicator (hmeas t)).aemeasurable)
    _ = _ := by
      apply tsum_congr
      intro t
      simp only [f, lintegral_indicator_const (hmeas t), one_mul]

/-- A positive first visit is later than t exactly when the finite path
prefix avoids the window at times 1 through t. -/
theorem positive_visit_tail_iff {X : Type*} (U : Finset X) (w : ℕ → X) (t : ℕ) :
    (t : ℕ∞) < sInf {a : ℕ∞ | ∃ j : ℕ, a = j ∧ 1 ≤ a ∧ w j ∈ U} ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ t → w j ∉ U := by
  constructor
  · intro late j hj hle hmem
    have hit : (j : ℕ∞) ∈ {a : ℕ∞ | ∃ k : ℕ, a = k ∧ 1 ≤ a ∧ w k ∈ U} :=
      ⟨j, rfl, by exact_mod_cast hj, hmem⟩
    have bound : (j : ℕ∞) ≤ t := by exact_mod_cast hle
    exact (not_lt_of_ge ((sInf_le hit).trans bound)) late
  · intro avoid
    have bound : ((t + 1 : ℕ) : ℕ∞) ≤ sInf {a : ℕ∞ | ∃ j : ℕ, a = j ∧ 1 ≤ a ∧ w j ∈ U} := by
      apply le_sInf
      rintro _ ⟨j, rfl, hj, hmem⟩
      have hpos : 1 ≤ j := by exact_mod_cast hj
      have hgt : t < j := lt_of_not_ge (fun hle => avoid j hpos hle hmem)
      exact_mod_cast hgt
    exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self t)).trans_le bound

/-- The expected time of the first positive visit is the sum of finite-window
avoidance probabilities under any path measure with measurable state singletons. -/
theorem elapsed_positive_visit_eq_avoid_sum {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (U : Finset X) (μ : Measure (ℕ → X)) :
    (∫⁻ w, (sInf {a : ℕ∞ | ∃ j : ℕ, a = j ∧ 1 ≤ a ∧ w j ∈ U}).toENNReal ∂μ) =
      ∑' t : ℕ, μ {w | ∀ j : ℕ, 1 ≤ j → j ≤ t → w j ∉ U} := by
  let τ (w : ℕ → X) := sInf {a : ℕ∞ | ∃ j : ℕ, a = j ∧ 1 ≤ a ∧ w j ∈ U}
  have tails (t : ℕ) :
      {w | (t : ℕ∞) < τ w} = ⋂ j : ℕ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j ≤ t), {w | w j ∉ U} := by
    ext w
    simpa only [Set.mem_ofPred_eq, Set.mem_iInter, τ] using positive_visit_tail_iff U w t
  have ht (t : ℕ) : MeasurableSet {w | (t : ℕ∞) < τ w} := by
    rw [tails t]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact (U.measurableSet.preimage (measurable_pi_apply j)).compl
  change (∫⁻ w, (τ w).toENNReal ∂μ) = _
  rw [elapsed_mean_eq_tail_sum μ τ ht]
  apply tsum_congr
  intro t
  congr 1
  ext w
  exact positive_visit_tail_iff U w t

/-- The second trace-cost identity follows from the one-visit cost, the
Markov restart recurrence, and stationarity of the uniform law. -/
theorem elapsed_excess_sum_of_recurrence {X : Type*} [Fintype X]
    (K : X → X → ℝ) (M : ℕ → X → ℝ) (C : ℝ)
    (hcol : ∀ y, ∑ x, K x y = 1)
    (hzero : ∀ x, M 0 x = 0)
    (hfirst : ∑ x, M 1 x = C)
    (hstep : ∀ t x, M (t + 1) x = M 1 x + ∑ y, K x y * M t y)
    (t : ℕ) :
    (∑ x, (M t x - (t : ℝ))) = (t : ℝ) * (C - (Fintype.card X : ℝ)) := by
  have preserve (v : X → ℝ) : (∑ x, ∑ y, K x y * v y) = ∑ y, v y := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
  have mean (s : ℕ) : (∑ x, M s x) = (s : ℝ) * C := by
    induction s with
    | zero => simp [hzero]
    | succ s ih =>
      calc
        _ = ∑ x, (M 1 x + ∑ y, K x y * M s y) := Finset.sum_congr rfl fun x _ => hstep s x
        _ = _ := by
          rw [Finset.sum_add_distrib, hfirst, preserve, ih, Nat.cast_succ]
          ring
  rw [Finset.sum_sub_distrib, mean]
  simp
  ring

end ExpanderTraceCost
