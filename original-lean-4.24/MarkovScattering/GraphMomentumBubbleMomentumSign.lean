import MarkovScattering.GraphMomentumBubbleMomentumReadout

namespace MarkovScattering.GraphMomentum.Polygon
open MeasureTheory
open scoped BigOperators
noncomputable section

/-- Reflection swaps the two equal-mass propagators. Their squared difference
has strictly positive integral at each nonzero external momentum. -/
theorem momentumSubtractedBubbleIntegral_equal_mass_neg {m : ℝ} (hm : 0 < m)
    {p : Fin 4 → ℝ} (hp : p ≠ 0) : momentumSubtractedBubbleIntegral m m p < 0 := by
  let f := ordinaryBubblePropagator m
  let D := bubbleMomentumDifference m m p
  let R := fun k : Fin 4 → ℝ => -p + -k
  let S := fun k : Fin 4 → ℝ => (f (k+p) - f k)^2
  have hf (k : Fin 4 → ℝ) : f (-k) = f k := by
    simp [f, ordinaryBubblePropagator, Pi.neg_apply]
  have hi : Integrable D := bubbleMomentumDifference_integrable hm hm p
  have hR : MeasurePreserving R volume volume := by
    exact (measurePreserving_add_left volume (-p)).comp (Measure.measurePreserving_neg volume)
  have hir : Integrable (fun k => D (R k)) :=
    (hR.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hchange : (∫ k, D (R k)) = ∫ k, D k := by
    unfold R
    rw [integral_neg_eq_self (fun k => D (-p + k)) volume, integral_add_left_eq_self]
  have he (k : Fin 4 → ℝ) : S k = -(D k + D (R k)) := by
    have hr : R k = -(k+p) := by dsimp [R]; abel
    have hrp : R k + p = -k := by dsimp [R]; abel
    change (f (k+p)-f k)^2 = -(f k * (f (k+p)-f k) +
      f (R k) * (f (R k + p)-f (R k)))
    rw [hrp, hr, hf, hf]
    ring
  have hs : Integrable S := by
    simpa only [funext he] using (hi.add hir).neg
  have hc : Continuous f := by
    have h : f = fun k => Lattice.flatLine m 0 k := by
      funext k
      rw [Lattice.flatLine_zero]
      rfl
    rw [h]
    exact (Lattice.continuous_flatLine hm).comp (continuous_const.prodMk continuous_id)
  have hpositive : 0 < ∑ j, (p j)^2 := by
    obtain ⟨j,hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra! h
      exact hp (funext h)
    exact (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ j))
  have hdiff : f p < f 0 := by
    unfold f ordinaryBubblePropagator
    simp only [Pi.zero_apply, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero, add_zero]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have hS : 0 < ∫ k, S k := by
    apply integral_pos_of_integrable_nonneg_nonzero
      ((((hc.comp (continuous_id.add continuous_const)).sub hc).pow 2)) hs
      (fun k => sq_nonneg _) (x := 0)
    change (f (0+p) - f 0)^2 ≠ 0
    rw [zero_add]
    exact pow_ne_zero _ (sub_ne_zero.mpr hdiff.ne)
  have heI : (∫ k, S k) = -((∫ k, D k) + ∫ k, D (R k)) := by
    simp only [funext he, integral_neg]
    rw [integral_add hi hir]
  rw [hchange] at heI
  unfold momentumSubtractedBubbleIntegral
  exact mul_neg_of_pos_of_neg (by positivity) (show (∫ k, D k) < 0 by linarith)

end
end MarkovScattering.GraphMomentum.Polygon
