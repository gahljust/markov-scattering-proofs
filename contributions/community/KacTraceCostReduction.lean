import Definitions.Def_InducedExpanderTest989_Structural_Chains
import KacTraceCostHelpers

open scoped BigOperators ENNReal

namespace InducedExpanderTest989.Structural

noncomputable section

private def meanTraceTime {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (t : ℕ) (x : Fin n) : ℝ :=
  (elapsedMean (pathLaw (graphWalk d G) x) (fun w => traceTime U w t)).toReal

/-- Conditional proof of the original Lemma 4.4 conclusion. The inputs
are the uniform Kac identity in avoidance-tail coordinates, symmetry and
stochasticity of the trace matrix, and the stopped-walk restart recurrence. -/
theorem kac_trace_cost_reduction {n d : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (hU : U.Nonempty)
    (hweighted :
      (∑ x ∈ U, ((coreComponent G U).card : ℝ)⁻¹ *
        (∑' t : ℕ, (pathLaw (graphWalk d G) x)
          {w | ∀ j : ℕ, 1 ≤ j → j ≤ t → w j ∉ U}).toReal) = 1)
    (hsymm : (traceMatrix d G U).IsSymm)
    (hstoch : Stochastic (traceMatrix d G U))
    (hstep : ∀ (t : ℕ) (x : U),
      (elapsedMean (pathLaw (graphWalk d G) x.val) (fun w => traceTime U w (t + 1))).toReal =
        (elapsedMean (pathLaw (graphWalk d G) x.val) (fun w => traceTime U w 1)).toReal +
          ∑ y : U, traceMatrix d G U x y *
            (elapsedMean (pathLaw (graphWalk d G) y.val) (fun w => traceTime U w t)).toReal) :
    (∑ x ∈ U, (elapsedMean (pathLaw (graphWalk d G) x)
      (fun w => traceTime U w 1)).toReal) = (coreComponent G U).card ∧
    ∀ t : ℕ, 1 ≤ t →
      (∑ x ∈ U, ((elapsedMean (pathLaw (graphWalk d G) x)
        (fun w => traceTime U w t)).toReal - t)) =
      (t : ℝ) * ((coreComponent G U).card - (U.card : ℝ)) := by
  classical
  let C : ℝ := (coreComponent G U).card
  let M (t : ℕ) (x : U) := meanTraceTime d G U t x.val
  have hC : C ≠ 0 := by
    obtain ⟨x, hx⟩ := hU
    have hmem : x ∈ coreComponent G U := by
      unfold coreComponent
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ⟨SimpleGraph.Walk.nil⟩⟩
    dsimp [C]
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hmem⟩).ne'
  have hone (x : Fin n) :
      meanTraceTime d G U 1 x = (∑' t : ℕ, (pathLaw (graphWalk d G) x)
        {w | ∀ j : ℕ, 1 ≤ j → j ≤ t → w j ∉ U}).toReal := by
    simpa only [meanTraceTime, elapsedMean, traceTime, zero_add, firstVisit] using
      congrArg ENNReal.toReal
        (ExpanderTraceCost.elapsed_positive_visit_eq_avoid_sum U (pathLaw (graphWalk d G) x))
  have hsum : C⁻¹ * (∑ x : U, M 1 x) = 1 := by
    rw [← Finset.mul_sum] at hweighted
    simpa only [← hone, M, C, Finset.sum_subtype U (fun _ => Iff.rfl)] using hweighted
  have hfirst : (∑ x : U, M 1 x) = C := by
    calc
      _ = C * (C⁻¹ * (∑ x : U, M 1 x)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hC, one_mul]
      _ = _ := by rw [hsum, mul_one]
  have hcol (y : U) : (∑ x : U, traceMatrix d G U x y) = 1 := by
    calc
      _ = ∑ x : U, traceMatrix d G U y x := Finset.sum_congr rfl fun x _ => by
        simpa only [Matrix.transpose_apply] using congrFun (congrFun hsymm y) x
      _ = 1 := Matrix.sum_row_of_mem_rowStochastic hstoch y
  have hzero (x : U) : M 0 x = 0 := by simp [M, meanTraceTime, elapsedMean, traceTime]
  constructor
  · simpa only [M, meanTraceTime, C, Finset.sum_subtype U (fun _ => Iff.rfl)] using hfirst
  · intro t _
    have h := ExpanderTraceCost.elapsed_excess_sum_of_recurrence (traceMatrix d G U)
      M C hcol hzero hfirst hstep t
    simpa only [M, meanTraceTime, C, Finset.sum_subtype U (fun _ => Iff.rfl), Fintype.card_coe] using h

end
end InducedExpanderTest989.Structural
