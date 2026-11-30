import MarkovScattering.GraphMomentumPolygon4Cycle
import MarkovScattering.GraphMomentumBubbleMomentumSubtraction

/-! A uniform lattice bound and two-stage finite cycle convergence for the
four-dimensional bubble with a zero external momentum subtraction. -/

namespace MarkovScattering.GraphMomentum.Polygon
noncomputable section
open MeasureTheory Filter Topology Lattice FlatLoops
open scoped BigOperators

/-- The finite-spacing integrand with zero external momentum subtracted. -/
def latticeBubbleDiff (m b a : ℝ) (p k : Fin 4 → ℝ) : ℝ :=
  flatLine m a k * (flatLine b a (k+p) - flatLine b a k)

private def latticeDelta (a : ℝ) (p k : Fin 4 → ℝ) : ℝ :=
  ∑ j, ((latticeMomentum a (k j+p j))^2 - (latticeMomentum a (k j))^2)

private theorem abs_latticeMomentum (a x : ℝ) : |latticeMomentum a x| ≤ |x| := by
  unfold latticeMomentum
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

private theorem latticeDelta_bound (a : ℝ) (p k : Fin 4 → ℝ) :
    |latticeDelta a p k| ≤ (8 * ‖p‖ + 4 * ‖p‖^2) * (1 + ‖k‖^2)^(1/2 : ℝ) := by
  have hk j : |k j| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg k)).1 le_rfl j
  have hp j : |p j| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg p)).1 le_rfl j
  let V := (1 + ‖k‖^2)^(1/2 : ℝ)
  have hVs : V = Real.sqrt (1 + ‖k‖^2) := (Real.sqrt_eq_rpow _).symm
  have hVk : ‖k‖ ≤ V := by
    rw [hVs, Real.le_sqrt (norm_nonneg _) (by positivity)]
    linarith
  have hV1 : 1 ≤ V := by
    rw [hVs, Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖k‖]
  unfold latticeDelta
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j : Fin 4, (2 * ‖p‖ + ‖p‖^2) * V := by
      apply Finset.sum_le_sum
      intro j _
      let x := latticeMomentum a (k j+p j)
      let y := latticeMomentum a (k j)
      change |x^2-y^2| ≤ _
      rw [show x^2-y^2 = (x-y)*(x+y) by ring, abs_mul]
      have hxy : |x+y| ≤ 2*‖k‖ + ‖p‖ := by
        have hx := (abs_latticeMomentum a (k j+p j)).trans (abs_add_le _ _)
        have hy := abs_latticeMomentum a (k j)
        have h := abs_add_le x y
        change |x| ≤ |k j|+|p j| at hx
        change |y| ≤ |k j| at hy
        linarith [hk j, hp j]
      refine (mul_le_mul ((latticeMomentum_shift a (k j) (p j)).trans (hp j)) hxy
        (abs_nonneg _) (norm_nonneg _)).trans ?_
      have h₂ := mul_le_mul_of_nonneg_left hVk (by positivity : 0 ≤ 2 * ‖p‖)
      have h₃ := le_mul_of_one_le_right (sq_nonneg ‖p‖) hV1
      nlinarith
    _ = _ := by simp [V]; ring

private theorem lattice_resolvent {b : ℝ} (hb : 0 < b) (m a : ℝ)
    (p k : Fin 4 → ℝ) :
    latticeBubbleDiff m b a p k =
      -latticeDelta a p k * (flatLine m a k * flatLine b a (k+p) * flatLine b a k) := by
  have h₀ : b^2 + ∑ j, (latticeMomentum a (k j))^2 ≠ 0 := by positivity
  have h₁ : b^2 + ∑ j, (latticeMomentum a (k j+p j))^2 ≠ 0 := by positivity
  unfold latticeBubbleDiff
  have he : flatLine b a (k+p) - flatLine b a k =
      -latticeDelta a p k * (flatLine b a (k+p) * flatLine b a k) := by
    unfold latticeDelta
    rw [Finset.sum_sub_distrib]
    change (b^2 + ∑ j, (latticeMomentum a (k j+p j))^2)⁻¹ -
      (b^2 + ∑ j, (latticeMomentum a (k j))^2)⁻¹ = _
    change _ = -((∑ j, (latticeMomentum a (k j+p j))^2) -
      (∑ j, (latticeMomentum a (k j))^2)) *
      ((b^2 + ∑ j, (latticeMomentum a (k j+p j))^2)⁻¹ *
       (b^2 + ∑ j, (latticeMomentum a (k j))^2)⁻¹)
    field_simp [h₀,h₁]
    ring
  rw [he]
  ring

private def majorant (m b : ℝ) (p k : Fin 4 → ℝ) : ℝ :=
  ((8 * ‖p‖ + 4 * ‖p‖^2) * (lineConstant m (0 : Fin 4 → ℝ) *
    lineConstant b p * lineConstant b (0 : Fin 4 → ℝ))) *
      (1+‖k‖^2)^(-(5:ℝ)/2)

private theorem majorant_integrable (m b : ℝ) (p : Fin 4 → ℝ) : Integrable (majorant m b p) := by
  have hd : (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) < 5 := by
    rw [Module.finrank_fintype_fun_eq_card]
    norm_num
  exact (integrable_rpow_neg_one_add_norm_sq hd).const_mul _

private theorem majorant_bounds {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (a : ℝ) (p k : Fin 4 → ℝ) :
    ‖(box a).indicator (latticeBubbleDiff m b a p) k‖ ≤ majorant m b p k := by
  by_cases hk : k ∈ box a
  · rw [Set.indicator_of_mem hk]
    let R := 1 + ‖k‖^2
    have hR : 0 < R := by dsimp [R]; positivity
    have he₀ (x : ℝ) (hx : 0 < x) : flatLine x a k ≤ lineConstant x (0 : Fin 4 → ℝ) * R⁻¹ := by
      simpa [R] using shifted_line_bound hx (0 : Fin 4 → ℝ) k hk
    rw [Real.norm_eq_abs, lattice_resolvent hb, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (flatLine_pos hm a _).le (flatLine_pos hb a _).le)
        (flatLine_pos hb a _).le)]
    have hTri : flatLine m a k * flatLine b a (k+p) * flatLine b a k ≤
        (lineConstant m (0 : Fin 4 → ℝ) * R⁻¹) *
        (lineConstant b p * R⁻¹) * (lineConstant b (0 : Fin 4 → ℝ) * R⁻¹) := by
      have h₁ := he₀ m hm
      have h₂ := shifted_line_bound hb p k hk
      have h₃ := he₀ b hb
      exact mul_le_mul (mul_le_mul h₁ h₂ (flatLine_pos hb a (k+p)).le
        ((flatLine_pos hm a k).le.trans h₁))
        h₃ (flatLine_pos hb a k).le
        (mul_nonneg ((flatLine_pos hm a k).le.trans h₁)
          ((flatLine_pos hb a (k+p)).le.trans h₂))
    apply (mul_le_mul (latticeDelta_bound a p k) hTri
      (mul_nonneg (mul_nonneg (flatLine_pos hm a _).le (flatLine_pos hb a _).le)
        (flatLine_pos hb a _).le)
      (by positivity)).trans
    change (8 * ‖p‖ + 4 * ‖p‖^2) * R^(1/2 : ℝ) * _ ≤ _ * R^(-(5:ℝ)/2)
    have hpowers : R^(1/2 : ℝ) * R⁻¹ * R⁻¹ * R⁻¹ = R^(-(5:ℝ)/2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hR]
      congr 1
      ring
    rw [← hpowers]
    exact le_of_eq (by ring)
  · rw [Set.indicator_of_notMem hk, norm_zero]
    unfold majorant lineConstant
    positivity

private theorem latticeBubble_continuous {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (p : Fin 4 → ℝ) : Continuous (fun z : ℝ × (Fin 4 → ℝ) => latticeBubbleDiff m b z.1 p z.2) := by
  exact (continuous_flatLine hm).mul
    (((continuous_flatLine hb).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      (continuous_flatLine hb))

theorem momentum_subtraction_remove_spacing {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (p : Fin 4 → ℝ) :
    Tendsto (fun a => ∫ k in box a, latticeBubbleDiff m b a p k) (𝓝 (0:ℝ))
      (𝓝 (∫ k, bubbleMomentumDifference m b p k)) := by
  have he : latticeBubbleDiff m b 0 p = bubbleMomentumDifference m b p := by
    funext k
    simp only [latticeBubbleDiff, flatLine_zero, bubbleMomentumDifference, ordinaryBubblePropagator]
  rw [← he]
  simp_rw [← integral_indicator (measurable_box _)]
  apply tendsto_integral_filter_of_dominated_convergence (majorant m b p)
  · exact .of_forall fun a =>
      (((latticeBubble_continuous hm hb p).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable).indicator (measurable_box a)
  · exact .of_forall fun a => ae_of_all _ (majorant_bounds hm hb a p)
  · exact majorant_integrable m b p
  · apply ae_of_all
    intro k
    have hc := ((latticeBubble_continuous hm hb p).comp
      (continuous_id.prodMk (continuous_const (y := k)))).continuousAt.tendsto (x := 0)
    apply hc.congr'
    filter_upwards [eventually_in_box k] with a ha
    exact (Set.indicator_of_mem ha _).symm

private def bubbleMasses {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    ∀ i : Fin 2, 0 < (![m,b] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> assumption

private theorem weight_eq (m b a : ℝ) (p k : Fin 4 → ℝ) :
    weights ![m,b] ![(0 : Fin 4 → ℝ),p] a k - weights ![m,b] ![(0 : Fin 4 → ℝ),0] a k =
      latticeBubbleDiff m b a p k := by
  simp [weights, latticeBubbleDiff, Fin.prod_univ_succ, mul_sub]

private theorem weights_integrableOn_box {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i)
    (q : Fin 2 → Fin 4 → ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (weights m q a) (box a) := by
  have he : box a = {k : Fin 4 → ℝ | ∀ j, k j ∈ Set.Icc (-Real.pi/a) (Real.pi/a)} := by
    ext k
    simp only [box, Set.mem_setOf_eq, Set.mem_Icc]
    apply forall_congr'
    intro j
    rw [abs_le, div_le_iff₀ ha, le_div_iff₀ ha, mul_comm a]
  have hC : IsCompact (box (C := Fin 4) a) := by
    rw [he]
    exact isCompact_pi_infinite (s := fun _ : Fin 4 => Set.Icc (-Real.pi/a) (Real.pi/a))
      (fun _ => isCompact_Icc)
  exact ((weights_continuous m q hm).comp
    (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hC

def momentumSubtractedBubbleIntegral (m b : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (1/(2*Real.pi))^4 * ∫ k, bubbleMomentumDifference m b p k

/-- At fixed positive spacing take the finite cycle grid limit, then remove the spacing. -/
theorem finite_to_momentum_subtracted_bubble4 {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (p : Fin 4 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ n in atTop,
      dist (cycleCalibrated n ha (bubbleMasses hm hb) ![(0 : Fin 4 → ℝ),p] -
        cycleCalibrated n ha (bubbleMasses hm hb) ![(0 : Fin 4 → ℝ),0])
        (momentumSubtractedBubbleIntegral m b p : ℂ) < ε := by
  let c : ℝ := (1/(2*Real.pi))^4
  have half : 0 < ε/2 := by linarith
  have houter := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((momentum_subtraction_remove_spacing hm hb p).const_mul c)
  filter_upwards [(Metric.tendsto_nhds.mp houter _ half).filter_mono nhdsWithin_le_nhds] with a hbox
  change dist ((c * ∫ k in box a, latticeBubbleDiff m b a p k : ℝ) : ℂ)
    (momentumSubtractedBubbleIntegral m b p : ℂ) < ε/2 at hbox
  intro ha
  have h₀ := grid_to_box ha (bubbleMasses hm hb) ![(0 : Fin 4 → ℝ),p]
  have h₁ := grid_to_box ha (bubbleMasses hm hb) ![(0 : Fin 4 → ℝ),0]
  have hin := h₀.sub h₁
  change Tendsto _ _ (𝓝 (((c * ∫ k in box a, weights ![m,b] ![(0 : Fin 4 → ℝ),p] a k : ℝ) : ℂ) -
    ((c * ∫ k in box a, weights ![m,b] ![(0 : Fin 4 → ℝ),0] a k : ℝ) : ℂ))) at hin
  rw [← Complex.ofReal_sub, ← mul_sub, ← integral_sub
    (weights_integrableOn_box (bubbleMasses hm hb) _ ha)
    (weights_integrableOn_box (bubbleMasses hm hb) _ ha)] at hin
  simp_rw [weight_eq] at hin
  filter_upwards [Metric.tendsto_nhds.mp hin _ half] with n hn
  simp only [cycleCalibrated_eq]
  exact (dist_triangle _ ((c * ∫ k in box a, latticeBubbleDiff m b a p k : ℝ) : ℂ) _).trans_lt
    (by linarith)

end
end MarkovScattering.GraphMomentum.Polygon
