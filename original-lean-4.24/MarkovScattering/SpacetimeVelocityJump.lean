import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Real.Sqrt

/-!
# The two-phase velocity-jump generator in axial coordinates

For the 3D uniform direction law, an observer aligned with the tilt sees the axial
cosine on [-1,1], with redraw density 1/2. In these coordinates the two dwell phases
are retained while azimuth has been integrated out. The first phase advances to the
second at rate gamma, and the second redraws the cosine and returns to the first at
the same rate. Exponential displacement tilt adds the potential q*c, with c the
axial cosine and q the signed axial momentum.

This file takes the axial cosine law as the definition of the reduced generator.
The result concerns its positive generator eigenvalue.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open Set MeasureTheory

/-- Uniform redraw projected onto the axial direction. -/
def axialRedraw (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ c in (-1 : ℝ)..1, f c

/-- First and second dwell-phase observables. -/
abbrev AxialObservable := (ℝ → ℝ) × (ℝ → ℝ)

/-- The generator with exponential displacement tilt in the axial direction. -/
def axialTiltedGenerator (γ q : ℝ) (f : AxialObservable) : AxialObservable :=
  (fun c => γ * (f.2 c - f.1 c) + q * c * f.1 c,
   fun c => γ * (axialRedraw f.1 - f.2 c) + q * c * f.2 c)

theorem axialDoppler_pos {E q c : ℝ} (hE : |q| < E)
    (hc : c ∈ Icc (-1 : ℝ) 1) : 0 < E - q * c := by
  have hc' : |c| ≤ 1 := abs_le.mpr hc
  have hqc : q * c ≤ |q| := calc
    q * c ≤ |q * c| := le_abs_self _
    _ = |q| * |c| := abs_mul _ _
    _ ≤ |q| * 1 := mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
    _ = |q| := mul_one _
  linarith only [hqc, hE]

theorem axialRedraw_reciprocal_square {E q : ℝ} (hE : |q| < E) :
    axialRedraw (fun c => 1 / (E - q * c) ^ 2) = 1 / (E ^ 2 - q ^ 2) := by
  have hEpos := (abs_nonneg q).trans_lt hE
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hD {c : ℝ} (hc : c ∈ uIcc (-1 : ℝ) 1) : 0 < E - q * c :=
    axialDoppler_pos hE (by simpa only [uIcc_of_le hle] using hc)
  have hcontinuous : ContinuousOn (fun c : ℝ => 1 / (E - q * c) ^ 2) (uIcc (-1 : ℝ) 1) :=
    continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      (fun _ hc => pow_ne_zero _ (hD hc).ne')
  have hderiv (c : ℝ) (hc : c ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t / (E * (E - q * t))) (1 / (E - q * c) ^ 2) c := by
    have hden := (((hasDerivAt_id c).const_mul q).const_sub E).const_mul E
    have h := (hasDerivAt_id c).div hden (mul_ne_zero hEpos.ne' (hD hc).ne')
    convert h using 1
    simp only [id_eq, mul_one]
    field_simp [hEpos.ne', (hD hc).ne']
    ring
  have hpos : 0 < E - q := by linarith only [hE, le_abs_self q]
  have hneg : 0 < E + q := by linarith only [hE, neg_le_abs q]
  unfold axialRedraw
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontinuous.intervalIntegrable]
  have hdiff : E ^ 2 - q ^ 2 = (E - q) * (E + q) := by ring
  rw [hdiff]
  field_simp [hEpos.ne', hpos.ne', hneg.ne']
  ring

/-- A positive real generator eigenpair, tested only on physical axial cosines. -/
def IsPositiveAxialEigenpair (γ q E : ℝ) (f : AxialObservable) : Prop :=
  ∀ c ∈ Icc (-1 : ℝ) 1,
    0 < f.1 c ∧ 0 < f.2 c ∧
    (axialTiltedGenerator γ q f).1 c = (E - γ) * f.1 c ∧
    (axialTiltedGenerator γ q f).2 c = (E - γ) * f.2 c

/-- The positive phase weights associated with the shell energy. -/
def axialEigenfunction (γ E q : ℝ) : AxialObservable :=
  (fun c => 1 / (E - q * c) ^ 2, fun c => 1 / (γ * (E - q * c)))

theorem axialEigenfunction_isPositive {γ E q : ℝ} (hγ : 0 < γ) (hE : |q| < E)
    (hmass : E ^ 2 - q ^ 2 = γ ^ 2) :
    IsPositiveAxialEigenpair γ q E (axialEigenfunction γ E q) := by
  intro c hc
  have hD := axialDoppler_pos hE hc
  have hr : axialRedraw (axialEigenfunction γ E q).1 = 1 / γ ^ 2 := by
    change axialRedraw (fun c => 1 / (E - q * c) ^ 2) = _
    rw [axialRedraw_reciprocal_square hE, hmass]
  refine ⟨one_div_pos.mpr (pow_pos hD _), one_div_pos.mpr (mul_pos hγ hD), ?_, ?_⟩
  · simp only [axialTiltedGenerator, axialEigenfunction]
    field_simp [hγ.ne', hD.ne']
    ring
  · change γ * (axialRedraw (axialEigenfunction γ E q).1 - (axialEigenfunction γ E q).2 c) + q * c * (axialEigenfunction γ E q).2 c = (E - γ) * (axialEigenfunction γ E q).2 c
    rw [hr]
    dsimp [axialEigenfunction]
    field_simp [hγ.ne', hD.ne']
    ring

/-- The projected two-phase generator has exactly the Minkowski positive-energy
shell as its positive eigenvalue branch above the streaming range. -/
theorem axialPositiveEigenpair_iff_minkowski_of_above_streaming {γ q E : ℝ} (hγ : 0 < γ)
    (hE : |q| < E) :
    (∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f) ↔
      E ^ 2 - q ^ 2 = γ ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    have hd : ∀ c ∈ Icc (-1 : ℝ) 1, (E - q * c) ^ 2 * f.1 c = γ ^ 2 * axialRedraw f.1 := by
      intro c hc
      obtain ⟨_, _, h1, h2⟩ := hf c hc
      change γ * (f.2 c - f.1 c) + q * c * f.1 c = (E - γ) * f.1 c at h1
      change γ * (axialRedraw f.1 - f.2 c) + q * c * f.2 c = (E - γ) * f.2 c at h2
      have h1' : (E - q * c) * f.1 c = γ * f.2 c := by linarith only [h1]
      have h2' : (E - q * c) * f.2 c = γ * axialRedraw f.1 := by linarith only [h2]
      calc
        _ = (E - q * c) * ((E - q * c) * f.1 c) := by ring
        _ = γ * ((E - q * c) * f.2 c) := by rw [h1']; ring
        _ = _ := by rw [h2']; ring
    have hc0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have hmass : 0 < γ ^ 2 * axialRedraw f.1 := by
      rw [← hd 0 hc0]
      exact mul_pos (pow_pos (axialDoppler_pos hE hc0) _) (hf 0 hc0).1
    have hf' : ∀ c ∈ uIcc (-1 : ℝ) 1,
        f.1 c = γ ^ 2 * axialRedraw f.1 * (1 / (E - q * c) ^ 2) := by
      intro c hc
      have hle : (-1 : ℝ) ≤ 1 := by norm_num
      rw [uIcc_of_le hle] at hc
      field_simp [(axialDoppler_pos hE hc).ne']
      simpa only [mul_comm (f.1 c)] using hd c hc
    have hr : axialRedraw f.1 = (γ ^ 2 * axialRedraw f.1) / (E ^ 2 - q ^ 2) := calc
      _ = axialRedraw (fun c => γ ^ 2 * axialRedraw f.1 * (1 / (E - q * c) ^ 2)) := by
        unfold axialRedraw
        congr 1
        exact intervalIntegral.integral_congr hf'
      _ = _ := by
        unfold axialRedraw at *
        rw [intervalIntegral.integral_const_mul]
        have h := axialRedraw_reciprocal_square hE
        unfold axialRedraw at h
        rw [mul_left_comm, h]
        ring
    have hrpos : 0 < axialRedraw f.1 :=
      pos_of_mul_pos_right hmass (sq_nonneg γ)
    have hdiff : 0 < E ^ 2 - q ^ 2 := by
      have hp : 0 < E - q := by linarith only [hE, le_abs_self q]
      have hn : 0 < E + q := by linarith only [hE, neg_le_abs q]
      nlinarith only [mul_pos hp hn]
    have heq := (eq_div_iff hdiff.ne').mp hr
    exact mul_left_cancel₀ hrpos.ne' (by simpa only [mul_comm (γ ^ 2)] using heq)
  · intro hmass
    exact ⟨axialEigenfunction γ E q, axialEigenfunction_isPositive hγ hE hmass⟩

/-- A positive eigenfunction forces the shifted eigenvalue above the streaming
range, without a spectral hypothesis on the candidate energy. -/
theorem axialPositiveEigenpair_above_streaming {γ q E : ℝ} {f : AxialObservable}
    (hγ : 0 < γ) (hf : IsPositiveAxialEigenpair γ q E f) : |q| < E := by
  have hD : ∀ c ∈ Icc (-1 : ℝ) 1, 0 < E - q * c := by
    intro c hc
    obtain ⟨hp, hp', h1, _⟩ := hf c hc
    change γ * (f.2 c - f.1 c) + q * c * f.1 c = (E - γ) * f.1 c at h1
    have hprod : (E - q * c) * f.1 c = γ * f.2 c := by linarith only [h1]
    exact pos_of_mul_pos_left (hprod.symm ▸ mul_pos hγ hp') hp.le
  have hleft := hD (-1) (by constructor <;> norm_num)
  have hright := hD 1 (by constructor <;> norm_num)
  rw [abs_lt]
  constructor <;> linarith only [hleft, hright]

/-- The positive generator eigenvalue branch is exactly the positive Minkowski shell. -/
theorem axialPositiveEigenpair_iff_minkowski {γ q E : ℝ} (hγ : 0 < γ) :
    (∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f) ↔
      0 < E ∧ E ^ 2 - q ^ 2 = γ ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    have hE := axialPositiveEigenpair_above_streaming hγ hf
    exact ⟨(abs_nonneg q).trans_lt hE,
      (axialPositiveEigenpair_iff_minkowski_of_above_streaming hγ hE).mp ⟨f, hf⟩⟩
  · rintro ⟨hE, hmass⟩
    have hE' : |q| < E := by
      rw [← sq_lt_sq₀ (abs_nonneg q) hE.le, sq_abs]
      nlinarith only [hmass, sq_pos_of_pos hγ]
    exact (axialPositiveEigenpair_iff_minkowski_of_above_streaming hγ hE').mpr hmass

theorem axialVelocityJump_shell (γ q : ℝ) (hγ : 0 < γ) :
    let E := Real.sqrt (γ ^ 2 + q ^ 2)
    |q| < E ∧ E ^ 2 - q ^ 2 = γ ^ 2 ∧
      ∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f := by
  dsimp
  have hsq : (Real.sqrt (γ ^ 2 + q ^ 2)) ^ 2 = γ ^ 2 + q ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hE : |q| < Real.sqrt (γ ^ 2 + q ^ 2) := by
    have hnonneg := Real.sqrt_nonneg (γ ^ 2 + q ^ 2)
    rw [← sq_lt_sq₀ (abs_nonneg q) hnonneg, sq_abs, hsq]
    nlinarith only [sq_pos_of_pos hγ]
  have hmass : (Real.sqrt (γ ^ 2 + q ^ 2)) ^ 2 - q ^ 2 = γ ^ 2 := by rw [hsq]; ring
  exact ⟨hE, hmass, (axialPositiveEigenpair_iff_minkowski hγ).2 ⟨(abs_nonneg q).trans_lt hE, hmass⟩⟩

end

end MarkovScattering.Spacetime
