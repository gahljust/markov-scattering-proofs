import MarkovScattering.ScalarBubble

/-! Convolution of two positive normalized Euclidean scalar propagators at
every real external frequency. The integral is over the full loop-energy line. -/

namespace MarkovScattering.ScalarConvolution
noncomputable section
open MeasureTheory Filter Topology ScalarBubble

private def quad (a p k : ℝ) := a^2 + (k-p)^2

private theorem quad_pos {a : ℝ} (ha : 0 < a) (p k : ℝ) : 0 < quad a p k := by
  unfold quad
  positivity

private def primitive (a b p A k : ℝ) :=
  (A/2) * (Real.log (quad a 0 k) - Real.log (quad b p k))

private def drift (a b p A k : ℝ) :=
  A * (k / quad a 0 k - (k-p) / quad b p k)

private theorem log_deriv {a : ℝ} (ha : 0 < a) (p k : ℝ) :
    HasDerivAt (fun z => Real.log (quad a p z)) (2*(k-p) / quad a p k) k := by
  have h := ((((hasDerivAt_id k).sub_const p).pow 2).const_add (a^2))
  convert h.log (quad_pos ha p k).ne' using 1
  simp [quad]

private theorem primitive_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p A k : ℝ) :
    HasDerivAt (primitive a b p A) (drift a b p A k) k := by
  convert ((log_deriv ha 0 k).sub (log_deriv hb p k)).const_mul (A/2) using 1
  unfold drift
  simp only [sub_zero]
  ring

private def scaled (a p u : ℝ) := (1-p*u)^2 + (a*u)^2

private theorem quad_rescale (a p : ℝ) {k : ℝ} (hk : k ≠ 0) :
    quad a p k = k^2 * scaled a p k⁻¹ := by
  unfold quad scaled
  field_simp
  ring

private theorem primitive_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p A : ℝ) (l : Filter ℝ)
    (hi : Tendsto (fun k : ℝ => k⁻¹) l (𝓝 0)) (hn : ∀ᶠ k in l, k ≠ 0) :
    Tendsto (primitive a b p A) l (𝓝 0) := by
  have hc : ContinuousAt (fun u => (A/2) * (Real.log (scaled a 0 u) - Real.log (scaled b p u))) 0 := by
    unfold scaled
    fun_prop (disch := norm_num)
  have ht := hc.tendsto.comp hi
  simp only [scaled, mul_zero, sub_zero, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.log_one, sub_self, mul_zero] at ht
  apply ht.congr'
  filter_upwards [hn] with k hk
  have hs (c q : ℝ) (hc' : 0 < c) : scaled c q k⁻¹ ≠ 0 := by
    intro h
    have := quad_rescale c q hk
    rw [h, mul_zero] at this
    exact (quad_pos hc' q k).ne' this
  change (A/2) * (Real.log (scaled a 0 k⁻¹) - Real.log (scaled b p k⁻¹)) =
    (A/2) * (Real.log (quad a 0 k) - Real.log (quad b p k))
  rw [quad_rescale a 0 hk, quad_rescale b p hk, Real.log_mul (pow_ne_zero 2 hk) (hs a 0 ha),
    Real.log_mul (pow_ne_zero 2 hk) (hs b p hb)]
  ring

theorem integrable_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    Integrable (fun k => line a k * line b (p-k)) := by
  have hd (c k : ℝ) (hc : 0 < c) : 0 < c^2+k^2 := by positivity
  have hcont : Continuous (fun k => line a k * line b (p-k)) := by
    unfold line
    fun_prop (disch := intros; positivity)
  apply ((line_integrable ha).mul_const (2/b)).mono' hcont.aestronglyMeasurable
  filter_upwards with k
  have h₁ : 0 ≤ line a k := div_nonneg (by positivity) (hd _ _ ha).le
  have h₂ : 0 ≤ line b (p-k) := div_nonneg (by positivity) (hd _ _ hb).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂)]
  apply mul_le_mul_of_nonneg_left _ h₁
  change 2*b/(b^2+(p-k)^2) ≤ 2/b
  rw [div_le_div_iff₀ (hd _ _ hb) hb]
  nlinarith [sq_nonneg (p-k)]

/-- One independent loop-energy integration, with the Fourier measure dk/(2π). -/
def convolution (a b p : ℝ) : ℝ :=
  (∫ k, line a k * line b (p-k)) / (2*Real.pi)

private def disc (a b p : ℝ) := (p^2+(a+b)^2)*(p^2+(a-b)^2)

private theorem disc_ne (a b : ℝ) {p : ℝ} (hp : p ≠ 0) : disc a b p ≠ 0 := by
  have h : 0 < p^2 := sq_pos_of_ne_zero hp
  unfold disc
  positivity

private theorem partial_fractions {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p ≠ 0) (k : ℝ) :
    line a k * line b (p-k) =
      drift a b p (8*a*b*p/disc a b p) k +
        ((2*b*(p^2+b^2-a^2)/disc a b p) * line a k +
        (2*a*(p^2+a^2-b^2)/disc a b p) * line b (k-p)) := by
  have h₁ := (quad_pos ha 0 k).ne'
  have h₂ := (quad_pos hb p k).ne'
  have h₃ := disc_ne a b hp
  unfold drift quad at *
  simp only [sub_zero] at *
  unfold line
  rw [show (p-k)^2 = (k-p)^2 by ring]
  field_simp [h₁,h₂,h₃]
  unfold disc
  ring

/-- Adding the line energies gives the exact result for every external frequency,
including the cases of equal line energies or zero injected frequency. -/
theorem convolution_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    convolution a b p = line (a+b) p := by
  by_cases hp : p = 0
  · subst p
    have h (k : ℝ) : line b (0-k) = line b k := by simp [line]
    unfold convolution
    simp_rw [h]
    change loopIntegral a b = _
    rw [loop_integral_eq ha hb]
    unfold line
    field_simp [show a+b ≠ 0 by positivity]
    ring
  let A := 8*a*b*p/disc a b p
  let B := 2*b*(p^2+b^2-a^2)/disc a b p
  let C := 2*a*(p^2+a^2-b^2)/disc a b p
  have hsplit (k : ℝ) : line a k * line b (p-k) =
      drift a b p A k + (B*line a k + C*line b (k-p)) := partial_fractions ha hb hp k
  have hB := (line_integrable ha).const_mul B
  have hC : Integrable (fun k => C * line b (k-p)) := ((line_integrable hb).comp_sub_right p).const_mul C
  have hsum : Integrable (fun k => B*line a k + C*line b (k-p)) := hB.add hC
  have hdrift : Integrable (drift a b p A) := by
    apply ((integrable_product ha hb p).sub hsum).congr
    filter_upwards with k
    change line a k * line b (p-k) - (B*line a k + C*line b (k-p)) = _
    rw [hsplit]
    ring
  have hzero : (∫ k, drift a b p A k) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto (primitive_deriv ha hb p A) hdrift
      (primitive_limit ha hb p A atBot tendsto_inv_atBot_zero (eventually_lt_atBot 0 |>.mono fun _ h => h.ne))
      (primitive_limit ha hb p A atTop tendsto_inv_atTop_zero (eventually_gt_atTop 0 |>.mono fun _ h => h.ne'))
  unfold convolution
  simp_rw [hsplit]
  rw [integral_add hdrift hsum, hzero, zero_add, integral_add hB hC,
    integral_const_mul, integral_const_mul, integral_sub_right_eq_self, line_integral ha, line_integral hb]
  unfold B C line
  have h₃ := disc_ne a b hp
  have h₄ : (a+b)^2+p^2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero,h₃,h₄]
  unfold disc
  ring

end
end MarkovScattering.ScalarConvolution
