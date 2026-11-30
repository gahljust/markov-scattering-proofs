import MarkovScattering.SpacetimeVelocityJump
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Doob velocity-jump observer

Conjugating the tilted generator by its positive eigenfunction gives explicit
holding and redraw rates. The stationary axial measure weights both phases
by the inverse cube of the Doppler factor. Its mean speed is momentum divided
by energy.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open Set MeasureTheory

/-- The redraw law of the tilted observer, expressed relative to uniform cosine. -/
def axialDoobRedraw (γ E q : ℝ) (f : ℝ → ℝ) : ℝ :=
  γ ^ 2 * axialRedraw (fun c => f c / (E - q * c) ^ 2)

theorem axialDoobRedraw_normalized {γ E q : ℝ} (hγ : 0 < γ)
    (hE : |q| < E) (hmass : E ^ 2 - q ^ 2 = γ ^ 2) :
    axialDoobRedraw γ E q (fun _ => 1) = 1 := by
  unfold axialDoobRedraw
  rw [axialRedraw_reciprocal_square hE, hmass, mul_one_div, div_self (pow_ne_zero _ hγ.ne')]

theorem axialDoobRedraw_nonneg (γ E q : ℝ) (f : ℝ → ℝ)
    (hf : ∀ c ∈ Icc (-1 : ℝ) 1, 0 ≤ f c) : 0 ≤ axialDoobRedraw γ E q f := by
  unfold axialDoobRedraw axialRedraw
  refine mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ?_)
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro c hc
  exact div_nonneg (hf c hc) (sq_nonneg _)

/-- The Doob transform, defined by conjugation by the positive phase weights. -/
def axialDoobGenerator (γ E q : ℝ) (f : AxialObservable) : AxialObservable :=
  let h := axialEigenfunction γ E q
  let L := axialTiltedGenerator γ q (fun c => h.1 c * f.1 c, fun c => h.2 c * f.2 c)
  (fun c => L.1 c / h.1 c - (E - γ) * f.1 c,
   fun c => L.2 c / h.2 c - (E - γ) * f.2 c)

/-- After conjugation, both phases have rate E-q*c. At the second transition
the new cosine is drawn using the normalizable inverse-square density. -/
theorem axialDoobGenerator_rates {γ E q : ℝ} (hγ : 0 < γ) (hE : |q| < E)
    (f : AxialObservable) (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) :
    (axialDoobGenerator γ E q f).1 c = (E - q * c) * (f.2 c - f.1 c) ∧
      (axialDoobGenerator γ E q f).2 c =
        (E - q * c) * (axialDoobRedraw γ E q f.1 - f.2 c) := by
  have hD := axialDoppler_pos hE hc
  constructor
  · simp only [axialDoobGenerator, axialTiltedGenerator, axialEigenfunction]
    field_simp [hγ.ne', hD.ne']
    ring
  · simp only [axialDoobGenerator, axialTiltedGenerator, axialEigenfunction, axialDoobRedraw]
    simp only [div_eq_mul_inv, mul_comm]
    field_simp [hγ.ne', hD.ne']
    ring

private theorem axialReciprocalPow_continuous {E q : ℝ} (hE : |q| < E) (n : ℕ) :
    ContinuousOn (fun c : ℝ => 1 / (E - q * c) ^ n) (Icc (-1 : ℝ) 1) :=
  continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow n)
    (fun _ hc => pow_ne_zero _ (axialDoppler_pos hE hc).ne')

/-- The unnormalized stationary weight is the same in both phases. -/
def axialDoobStationaryWeight (E q : ℝ) (f : AxialObservable) : ℝ :=
  axialRedraw (fun c => (f.1 c + f.2 c) / (E - q * c) ^ 3)

/-- The inverse-cube weights are stationary for the Doob generator on continuous observables. -/
theorem axialDoobStationaryWeight_generator {γ E q : ℝ} (hγ : 0 < γ)
    (hE : |q| < E) (hmass : E ^ 2 - q ^ 2 = γ ^ 2)
    (f : AxialObservable) (hf : ContinuousOn f.1 (Icc (-1 : ℝ) 1)) :
    axialDoobStationaryWeight E q (axialDoobGenerator γ E q f) = 0 := by
  let R := axialDoobRedraw γ E q f.1
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hcR : ContinuousOn (fun c : ℝ => R * (1 / (E - q * c) ^ 2)) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (axialReciprocalPow_continuous hE 2)
  have hcf0 : ContinuousOn (fun c : ℝ => f.1 c * (1 / (E - q * c) ^ 2)) (Icc (-1 : ℝ) 1) :=
    hf.mul (axialReciprocalPow_continuous hE 2)
  have hcf : ContinuousOn (fun c : ℝ => f.1 c / (E - q * c) ^ 2) (Icc (-1 : ℝ) 1) := by
    simpa only [mul_one_div] using hcf0
  have hcombine : axialDoobStationaryWeight E q (axialDoobGenerator γ E q f) =
      axialRedraw (fun c => R * (1 / (E - q * c) ^ 2) - f.1 c / (E - q * c) ^ 2) := by
    unfold axialDoobStationaryWeight axialRedraw
    congr 1
    apply intervalIntegral.integral_congr
    intro c hc
    rw [uIcc_of_le hle] at hc
    obtain ⟨h1, h2⟩ := axialDoobGenerator_rates hγ hE f c hc
    dsimp only
    rw [h1, h2]
    change ((E - q * c) * (f.2 c - f.1 c) + (E - q * c) * (R - f.2 c)) /
      (E - q * c) ^ 3 = _
    field_simp [(axialDoppler_pos hE hc).ne']
    ring
  rw [hcombine]
  unfold axialRedraw
  rw [intervalIntegral.integral_sub (hcR.intervalIntegrable_of_Icc hle)
    (hcf.intervalIntegrable_of_Icc hle), intervalIntegral.integral_const_mul, mul_sub, mul_left_comm]
  have hr := axialRedraw_reciprocal_square hE
  rw [hmass] at hr
  unfold axialRedraw at hr
  rw [hr]
  dsimp [R, axialDoobRedraw, axialRedraw]
  field_simp [hγ.ne']
  simp

/-- Exact affine moments of the inverse-cube stationary weight, including q=0. -/
theorem axialRedraw_reciprocal_cube_affine {E q : ℝ} (hE : |q| < E) (a b : ℝ) :
    axialRedraw (fun c => (a + b * c) / (E - q * c) ^ 3) =
      (a * E + b * q) / (E ^ 2 - q ^ 2) ^ 2 := by
  have hEpos := (abs_nonneg q).trans_lt hE
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hD {c : ℝ} (hc : c ∈ uIcc (-1 : ℝ) 1) : 0 < E - q * c :=
    axialDoppler_pos hE (by simpa only [uIcc_of_le hle] using hc)
  have hcontinuous0 :
      ContinuousOn (fun c : ℝ => (a + b * c) * (1 / (E - q * c) ^ 3)) (Icc (-1 : ℝ) 1) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
      (axialReciprocalPow_continuous hE 3)
  have hcontinuous :
      ContinuousOn (fun c : ℝ => (a + b * c) / (E - q * c) ^ 3) (Icc (-1 : ℝ) 1) := by
    simpa only [mul_one_div] using hcontinuous0
  let F (c : ℝ) := (a * c * (2 * E - q * c) + b * E * c ^ 2) /
    (2 * E ^ 2 * (E - q * c) ^ 2)
  have hderiv (c : ℝ) (hc : c ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt F ((a + b * c) / (E - q * c) ^ 3) c := by
    have hlin := (hasDerivAt_id c).const_mul q
    have hden := ((hlin.const_sub E).pow 2).const_mul (2 * E ^ 2)
    have hnum := (((hasDerivAt_id c).const_mul a).mul (hlin.const_sub (2 * E))).add
      (((hasDerivAt_id c).pow 2).const_mul (b * E))
    have hne : 2 * E ^ 2 * (E - q * c) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hEpos.ne'))
        (pow_ne_zero _ (hD hc).ne')
    have h := hnum.div hden hne
    convert h using 1
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id_eq, mul_one]
    have hnz := (hD hc).ne'
    generalize hDoppler : E - q * c = D at hnz ⊢
    field_simp [hEpos.ne', hnz]
    subst D
    ring
  have hpos : 0 < E - q := by linarith only [hE, le_abs_self q]
  have hneg : 0 < E + q := by linarith only [hE, neg_le_abs q]
  unfold axialRedraw
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcontinuous.intervalIntegrable_of_Icc hle)]
  dsimp [F]
  simp only [mul_neg_one, sub_neg_eq_add, mul_one]
  rw [show E ^ 2 - q ^ 2 = (E - q) * (E + q) by ring]
  field_simp [hEpos.ne', hpos.ne', hneg.ne']
  ring

/-- The stationary observer sees mean signed velocity equal to momentum/energy. -/
theorem axialDoobStationary_mean_velocity {E q : ℝ} (hE : |q| < E) :
    axialDoobStationaryWeight E q (fun c => c, fun c => c) /
      axialDoobStationaryWeight E q (fun _ => 1, fun _ => 1) = q / E := by
  unfold axialDoobStationaryWeight
  have hspeed := axialRedraw_reciprocal_cube_affine hE 0 2
  have htotal := axialRedraw_reciprocal_cube_affine hE 2 0
  simp only [zero_mul, zero_add, add_zero] at hspeed htotal
  rw [show (fun c : ℝ => (c + c) / (E - q * c) ^ 3) =
      (fun c => 2 * c / (E - q * c) ^ 3) by ext c; ring, hspeed]
  dsimp only
  rw [show (1 : ℝ) + 1 = 2 by norm_num, htotal]
  have hEpos := (abs_nonneg q).trans_lt hE
  have hdiff : 0 < E ^ 2 - q ^ 2 := by
    rw [show E ^ 2 - q ^ 2 = (E - q) * (E + q) by ring]
    exact mul_pos (by linarith only [hE, le_abs_self q]) (by linarith only [hE, neg_le_abs q])
  field_simp [hEpos.ne', hdiff.ne']

end

end MarkovScattering.Spacetime
