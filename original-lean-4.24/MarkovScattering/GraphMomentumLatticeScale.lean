import MarkovScattering.GraphMomentumLattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Scaling the probability of absorption gives the Euclidean continuum
propagator. The lattice spacing is a parameter of this family of measurements. -/

namespace MarkovScattering.GraphMomentum.Lattice
noncomputable section
open AddCircle Filter Topology
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type*} [Fintype D]

/-- A wave of physical momentum k has phase a*k per lattice step. -/
def angle (a : ℝ) (k : D → ℝ) : UnitAddTorus D := fun j => ((a*k j/(2*Real.pi) : ℝ) : UnitAddCircle)

private theorem phase_re_angle (a k : ℝ) :
    (fourier 1 ((a*k/(2*Real.pi) : ℝ) : UnitAddCircle)).re = Real.cos (a*k) := by
  rw [fourier_coe_apply]
  push_cast
  have he : (2 : ℂ)*Real.pi*Complex.I*1*((a:ℂ)*k/(2*Real.pi))/1 = (a*k:ℝ)*Complex.I := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [he]
  rw [Complex.exp_re]
  simp

private theorem sinc_mul (t : ℝ) : t * Real.sinc t = Real.sin t := by
  by_cases h : t=0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h,mul_div_cancel₀ _ h]

theorem symbol_angle (a : ℝ) (k : D → ℝ) :
    symbol (angle a k) = a^2 * ∑ j, (k j * Real.sinc (a*k j/2))^2 := by
  unfold symbol angle
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [phase_re_angle]
  have h := sinc_mul (a*k j/2)
  have hs : 2 - 2*Real.cos (a*k j) = 4 * Real.sin (a*k j/2)^2 := by
    have hcos := Real.cos_two_mul (a*k j/2)
    rw [show 2*(a*k j/2) = a*k j by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq (a*k j/2)]
  rw [hs,← h]
  ring

/-- The value at a=0 is defined by continuity in the spacing. -/
def flatLine (m a : ℝ) (k : D → ℝ) : ℝ :=
  (m^2 + ∑ j, (k j * Real.sinc (a*k j/2))^2)⁻¹

theorem flatLine_pos {m : ℝ} (hm : 0 < m) (a : ℝ) (k : D → ℝ) : 0 < flatLine m a k := by
  unfold flatLine
  positivity

theorem flatLine_le {m : ℝ} (hm : 0 < m) (a : ℝ) (k : D → ℝ) : flatLine m a k ≤ (m^2)⁻¹ := by
  unfold flatLine
  apply inv_anti₀ (sq_pos_of_pos hm)
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem continuous_flatLine {m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × (D → ℝ) => flatLine m p.1 p.2) := by
  unfold flatLine
  fun_prop (disch := intros; positivity)

theorem flatLine_zero (m : ℝ) (k : D → ℝ) : flatLine m 0 k = (m^2 + ∑ j, (k j)^2)⁻¹ := by
  simp [flatLine]

theorem rescaled_propagator {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (k : D → ℝ) :
    (a^2 : ℝ) * propagator ((a*m)^2) (by positivity) (angle a k) = (flatLine m a k : ℂ) := by
  change ((a^2:ℝ):ℂ) * (((a*m)^2 + symbol (angle a k) : ℝ) : ℂ)⁻¹ = _
  rw [symbol_angle]
  unfold flatLine
  norm_cast
  rw [mul_pow,← mul_add,mul_inv_rev]
  field_simp [ha.ne']

/-- The free Euclidean propagator in any finite momentum dimension, obtained
from path measurements of positive walks at successively smaller spacing. -/
theorem measured_flat_limit {m : ℝ} (hm : 0 < m) (k : D → ℝ) (q : D × Bool) :
    Tendsto (fun a : ℝ => (a^2 : ℝ) * ((∑' j, signal ((a*m)^2) (angle a k) j (some q)) /
      (scale D ((a*m)^2) : ℂ))) (𝓝[>] 0) (𝓝 (((m^2 + ∑ j, (k j)^2)⁻¹ : ℝ) : ℂ)) := by
  have hh : Continuous (fun a => (flatLine m a k : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_flatLine hm).comp (continuous_id.prodMk continuous_const))
  rw [← flatLine_zero]
  apply hh.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  rw [measured_propagator (sq_pos_of_pos (mul_pos ha hm)),rescaled_propagator hm ha]

end
end MarkovScattering.GraphMomentum.Lattice
