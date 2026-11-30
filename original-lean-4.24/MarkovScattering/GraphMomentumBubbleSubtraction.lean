import MarkovScattering.GraphMomentumPolygon4Cycle

/-! Subtract two massive bubble measurements at the same lattice resolution,
with the same external momentum and a different reference mass on one line.
The difference equals a convergent scalar triangle at every resolution. -/

namespace MarkovScattering.GraphMomentum.Polygon
noncomputable section
open MeasureTheory Filter Topology Lattice

private def pairPos {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    ∀ i : Fin 2, 0 < (![m,b] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> assumption

private def triplePos {m M b : ℝ} (hm : 0 < m) (hM : 0 < M) (hb : 0 < b) :
    ∀ i : Fin 3, 0 < (![m,M,b] : Fin 3 → ℝ) i := by
  intro i
  fin_cases i <;> assumption

/-- Changing the killing mass on one walk gives a resolvent identity
directly on the compact momentum torus. -/
theorem measuredLine_mass_difference {D : Type*} [Fintype D] {a m M : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hM : 0 < M) (p : UnitAddTorus D) :
    measuredLine hm ha p - measuredLine hM ha p =
      ((M^2-m^2 : ℝ) : ℂ) * measuredLine hm ha p * measuredLine hM ha p := by
  change (↑(a^2) : ℂ) * (↑((a*m)^2 + symbol p) : ℂ)⁻¹ -
    ↑(a^2) * (↑((a*M)^2+symbol p) : ℂ)⁻¹ = _
  unfold measuredLine propagator
  simp only [ContinuousMap.coe_smul,Pi.smul_apply,smul_eq_mul,ContinuousMap.coe_mk]
  norm_cast
  have hm' : 0 < (a*m)^2 + symbol p := add_pos_of_pos_of_nonneg (by positivity) (symbol_nonneg p)
  have hM' : 0 < (a*M)^2 + symbol p := add_pos_of_pos_of_nonneg (by positivity) (symbol_nonneg p)
  have hdiff (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
      a^2 * A⁻¹ - a^2 * B⁻¹ = (B-A)*a^2*(A⁻¹*B⁻¹) := by
    field_simp [hA,hB]
  rw [hdiff _ _ hm'.ne' hM'.ne',
    show (a*M)^2+symbol p-((a*m)^2+symbol p) = a^2*(M^2-m^2) by ring]
  ring

private def beta (m : ℝ) (q k : Fin 4 → ℝ) : ℝ :=
  (m^2 + ∑ j, (k j+q j)^2)⁻¹

/-- The subtraction is inside the continuum integral. Both measured bubbles
use the same second mass and the same pair of momentum offsets. -/
def bubbleDifference (m M b : ℝ) (u v k : Fin 4 → ℝ) : ℝ :=
  beta m u k * beta b v k - beta M u k * beta b v k

private theorem integrand_resolvent {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (b : ℝ) (u v k : Fin 4 → ℝ) :
    bubbleDifference m M b u v k =
      (M^2-m^2) * ∏ i : Fin 3,
        (((![m,M,b] : Fin 3 → ℝ) i)^2+∑ j, (k j+(![u,u,v] : Fin 3 → Fin 4 → ℝ) i j)^2)⁻¹ := by
  have hs : 0 ≤ ∑ j, (k j+u j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm' : 0 < m^2 + ∑ j, (k j+u j)^2 := by positivity
  have hM' : 0 < M^2 + ∑ j, (k j+u j)^2 := by positivity
  simp [bubbleDifference,beta,Fin.prod_univ_succ]
  field_simp [hm'.ne',hM'.ne']
  ring

theorem bubbleDifference_integrable {m M b : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hb : 0 < b) (u v : Fin 4 → ℝ) : Integrable (bubbleDifference m M b u v) := by
  simpa only [funext (integrand_resolvent hm hM b u v)] using
    (continuum_integrable ![m,M,b] ![u,u,v] (triplePos hm hM hb) (by decide)).const_mul (M^2-m^2)

def subtractedBubbleIntegral (m M b : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  (1/(2*Real.pi))^4 * ∫ k, bubbleDifference m M b u v k

theorem subtractedBubble_eq_triangle {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (b : ℝ)
    (u v : Fin 4 → ℝ) :
    subtractedBubbleIntegral m M b u v = (M^2-m^2)*physicalIntegral ![m,M,b] ![u,u,v] := by
  unfold subtractedBubbleIntegral physicalIntegral
  simp_rw [integrand_resolvent hm hM,integral_const_mul]
  change (1/(2*Real.pi))^4 * ((M^2-m^2)*_) = (M^2-m^2)*((1/(2*Real.pi))^4*_)
  ring

/-- Every convergent ordinary massive Euclidean polygon has a strictly
positive integral, including arbitrary independent real momentum shifts. -/
theorem physicalIntegral_pos {D I : Type*} [Fintype D] [Fintype I] {m : I → ℝ}
    (hm : ∀ i, 0 < m i) (q : I → D → ℝ) (h : Fintype.card D < 2 * Fintype.card I) :
    0 < physicalIntegral m q := by
  let f (k : D → ℝ) := ∏ i, ((m i)^2 + ∑ j, (k j + q i j)^2)⁻¹
  have hp (k : D → ℝ) : 0 < f k := by
    apply Finset.prod_pos
    intro i _
    apply inv_pos.mpr
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (hm i)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hs : Function.support f = Set.univ := by
    ext k
    simp [Function.mem_support,(hp k).ne']
  have hi : 0 < ∫ k, f k := by
    rw [integral_pos_iff_support_of_nonneg (fun k => (hp k).le) (continuum_integrable m q hm h),hs]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  change 0 < (1/(2*Real.pi))^Fintype.card D * ∫ k, f k
  exact mul_pos (by positivity) hi

theorem subtractedBubble_pos {m M b : ℝ} (hm : 0 < m) (hb : 0 < b) (hlt : m < M)
    (u v : Fin 4 → ℝ) : 0 < subtractedBubbleIntegral m M b u v := by
  have hM := hm.trans hlt
  rw [subtractedBubble_eq_triangle hm hM]
  exact mul_pos (by nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hM hm)])
    (physicalIntegral_pos (triplePos hm hM hb) ![u,u,v] (by decide))

/-- The finite difference uses actual momentum-conserving cycle readouts.
The equality holds before either regulator is removed. -/
theorem finite_bubble_subtraction (n : ℕ) {a m M b : ℝ} (ha : 0 < a)
    (hm : 0 < m) (hM : 0 < M) (hb : 0 < b) (u v : Fin 4 → ℝ) :
    cycleCalibrated n ha (pairPos hm hb) ![u,v] - cycleCalibrated n ha (pairPos hM hb) ![u,v] =
      ((M^2-m^2 : ℝ) : ℂ) * cycleCalibrated n ha (triplePos hm hM hb) ![u,u,v] := by
  simp only [cycleCalibrated_eq,calibrated,Grid.average]
  have he (p : UnitAddTorus (Fin 4)) :
      torusWeights ha (pairPos hm hb) ![u,v] p - torusWeights ha (pairPos hM hb) ![u,v] p =
      ((M^2-m^2 : ℝ) : ℂ)*torusWeights ha (triplePos hm hM hb) ![u,u,v] p := by
    simp [torusWeights,Fin.prod_univ_succ]
    rw [← sub_mul,measuredLine_mass_difference ha hm hM]
    push_cast
    ring
  rw [← mul_sub,← sub_div,← Finset.sum_sub_distrib]
  simp_rw [he]
  rw [← Finset.mul_sum]
  ring

/-- For any positive masses and fixed external offsets, the difference of the
two finite bubble measurements converges to the absolutely integrable
four-dimensional continuum subtraction. -/
theorem finite_to_subtracted_bubble4 {m M b : ℝ} (hm : 0 < m) (hM : 0 < M) (hb : 0 < b)
    (u v : Fin 4 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ n in atTop,
      dist (cycleCalibrated n ha (pairPos hm hb) ![u,v] - cycleCalibrated n ha (pairPos hM hb) ![u,v])
        (subtractedBubbleIntegral m M b u v : ℂ) < ε := by
  let c : ℂ := ((M^2-m^2 : ℝ) : ℂ)
  have hc : Continuous (fun z : ℂ => c*z) := continuous_const.mul continuous_id
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := (physicalIntegral ![m,M,b] ![u,u,v] : ℂ))) ε hε
  filter_upwards [cycle_to_polygon4 (triplePos hm hM hb) ![u,u,v] (by decide) hδ] with a h
  intro ha
  filter_upwards [h ha] with n hn
  rw [finite_bubble_subtraction n ha hm hM hb,subtractedBubble_eq_triangle hm hM,Complex.ofReal_mul]
  exact hball hn

end
end MarkovScattering.GraphMomentum.Polygon
