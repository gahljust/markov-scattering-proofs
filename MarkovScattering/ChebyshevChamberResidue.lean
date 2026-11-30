import MarkovScattering.ChebyshevChamberCoefficients
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Normalized residue of a consecutive Chebyshev numerator

On the angular normalization the coordinates are
`(cos ((d-1) θ), cos (d θ))`. The right-residue convention gives the
pullback coefficient `P * x'/F_y` in the angular variable. The pole
coefficient is obtained from the derivative of the single sine
denominator `sin ((d-1)*d*θ)`.
-/

namespace MarkovScattering.ChebyshevChamber

open Filter Topology Polynomial Polynomial.Chebyshev Real

noncomputable section

/-- The right-residue density in angular normalization coordinates. -/
def normalizedAngleDensity (d : ℤ) (P : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  P (cos (((d - 1 : ℤ) : ℝ) * θ)) (cos ((d : ℝ) * θ)) *
    ((-((d - 1 : ℤ) : ℝ) * sin (((d - 1 : ℤ) : ℝ) * θ)) /
      (-((T ℝ (d - 1)).derivative).eval (cos ((d : ℝ) * θ))))

/-- In angle coordinates the normalized denominator is a single sine of the
product frequency. This identity includes the right-residue sign. -/
theorem normalizedAngleDensity_eq_sine_quotient (d : ℤ) (hd : d ≠ 1)
    (P : ℝ → ℝ → ℝ) (θ : ℝ) (hsin : sin ((d : ℝ) * θ) ≠ 0) :
    normalizedAngleDensity d P θ =
      (P (cos (((d - 1 : ℤ) : ℝ) * θ)) (cos ((d : ℝ) * θ)) *
        sin (((d - 1 : ℤ) : ℝ) * θ) * sin ((d : ℝ) * θ)) /
      sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ) := by
  let m : ℝ := ((d - 1 : ℤ) : ℝ)
  let y : ℝ := (d : ℝ) * θ
  let D : ℝ := ((T ℝ (d - 1)).derivative).eval (cos y)
  have hm : m ≠ 0 := by
    dsimp [m]
    exact_mod_cast (sub_ne_zero.mpr hd)
  have hD : D * sin y = m * sin ((m * (d : ℝ)) * θ) := by
    dsimp [D]
    rw [T_derivative_eq_U, eval_mul, eval_intCast, mul_assoc, U_real_cos]
    have harg : (((d - 1 - 1 : ℤ) : ℝ) + 1) * y = (m * (d : ℝ)) * θ := by
      dsimp [m, y]
      push_cast
      ring
    rw [harg]
  by_cases hz : sin ((m * (d : ℝ)) * θ) = 0
  · have hDz : D = 0 := by
      rw [hz, mul_zero] at hD
      exact (mul_eq_zero.mp hD).resolve_right hsin
    unfold normalizedAngleDensity
    change _ * (-m * sin (m * θ) / -D) = _ / sin ((m * (d : ℝ)) * θ)
    rw [hz, hDz]
    simp
  · have hDz : D ≠ 0 := by
      intro h
      rw [h, zero_mul] at hD
      exact (mul_ne_zero hm hz) hD.symm
    have ratio :
        (-m * sin (m * θ)) / -D = (sin (m * θ) * sin y) / sin ((m * (d : ℝ)) * θ) := by
      apply (div_eq_div_iff (neg_ne_zero.mpr hDz) hz).2
      calc
        _ = -(sin (m * θ) * (m * sin ((m * (d : ℝ)) * θ))) := by ring
        _ = _ := by rw [← hD]; ring
    unfold normalizedAngleDensity
    change _ * ((-m * sin (m * θ)) / -D) = _ / sin ((m * (d : ℝ)) * θ)
    rw [ratio, ← mul_div_assoc, ← mul_assoc]

private theorem cos_ne_zero_of_sin_eq_zero {x : ℝ} (h : sin x = 0) : cos x ≠ 0 := by
  intro hz
  have hunit := sin_sq_add_cos_sq x
  rw [h, hz] at hunit
  norm_num at hunit

private theorem tendsto_sine_slope (M θ₀ : ℝ) (hcut : sin (M * θ₀) = 0) :
    Tendsto (fun θ : ℝ => sin (M * θ) / (θ - θ₀)) (𝓝[≠] θ₀) (𝓝 (M * cos (M * θ₀))) := by
  have h : HasDerivAt (fun θ : ℝ => sin (M * θ)) (M * cos (M * θ₀)) θ₀ := by
    simpa [mul_comm] using ((hasDerivAt_id θ₀).const_mul M).sin
  have h' := hasDerivAt_iff_tendsto_slope.mp h
  rw [slope_fun_def_field] at h'
  simpa only [hcut, sub_zero] using h'

/-- At a zero of the product-frequency sine, the punctured limit computes
the coefficient of the simple polar term for any continuous restricted
numerator. The theorem uses only the normalization map and a derivative. -/
theorem normalizedAngleDensity_residue_limit (d : ℤ) (hd : d ≠ 1) (P : ℝ → ℝ → ℝ)
    (θ₀ : ℝ) (hP : ContinuousAt (fun θ => P (cos (((d - 1 : ℤ) : ℝ) * θ))
      (cos ((d : ℝ) * θ))) θ₀)
    (hcut : sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) = 0)
    (hder : (((d - 1 : ℤ) : ℝ) * (d : ℝ)) *
      cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) ≠ 0) :
    Tendsto (fun θ => (θ - θ₀) * normalizedAngleDensity d P θ) (𝓝[≠] θ₀)
      (𝓝 ((P (cos (((d - 1 : ℤ) : ℝ) * θ₀)) (cos ((d : ℝ) * θ₀)) *
          sin (((d - 1 : ℤ) : ℝ) * θ₀) * sin ((d : ℝ) * θ₀)) /
        ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀)))) := by
  let m : ℝ := ((d - 1 : ℤ) : ℝ)
  let M : ℝ := m * (d : ℝ)
  have hslope := tendsto_sine_slope M θ₀ hcut
  have hleft : ContinuousAt (fun θ : ℝ => sin (m * θ)) θ₀ :=
    (continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
  have hright : ContinuousAt (fun θ : ℝ => sin ((d : ℝ) * θ)) θ₀ :=
    (continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
  have numerator := (hP.mul hleft).mul hright
  have hlimit := (numerator.tendsto.mono_left nhdsWithin_le_nhds).div hslope hder
  apply hlimit.congr'
  have side : ∀ᶠ θ in 𝓝[≠] θ₀, sin ((d : ℝ) * θ) ≠ 0 := by
    by_cases hside : sin ((d : ℝ) * θ₀) = 0
    · have hd₀ : (d : ℝ) ≠ 0 := by
        intro hd₀
        exact hder (by rw [hd₀, mul_zero, zero_mul])
      have hnz := mul_ne_zero hd₀ (cos_ne_zero_of_sin_eq_zero hside)
      filter_upwards [(tendsto_sine_slope d θ₀ hside).eventually (eventually_ne_nhds hnz)] with θ hθ
      intro hz
      exact hθ (by rw [hz, zero_div])
    · have sideT : Tendsto (fun θ : ℝ => sin ((d : ℝ) * θ)) (𝓝[≠] θ₀)
          (𝓝 (sin ((d : ℝ) * θ₀))) := hright.tendsto.mono_left nhdsWithin_le_nhds
      exact sideT.eventually (eventually_ne_nhds hside)
  filter_upwards [side] with θ hθ
  change (P (cos (m * θ)) (cos ((d : ℝ) * θ)) * sin (m * θ) * sin ((d : ℝ) * θ)) /
    (sin (M * θ) / (θ - θ₀)) = (θ - θ₀) * normalizedAngleDensity d P θ
  rw [normalizedAngleDensity_eq_sine_quotient d hd P θ hθ, div_div_eq_mul_div]
  dsimp [m, M]
  ring

/-- Evaluate the normalized polar coefficient for the proposed Chebyshev
numerator at every root angle of the common sine denominator. If either
individual sine is zero, the coefficient is zero. -/
theorem spectralNumerator_normalized_residue (d a b : ℤ) (hd : 3 ≤ d)
    (θ₀ : ℝ) (hcut : sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) = 0) :
    Tendsto (fun θ => (θ - θ₀) * normalizedAngleDensity d (spectralNumerator d a b) θ)
      (𝓝[≠] θ₀)
      (𝓝 ((spectralNumerator d a b (cos (((d - 1 : ℤ) : ℝ) * θ₀)) (cos ((d : ℝ) * θ₀)) *
          sin (((d - 1 : ℤ) : ℝ) * θ₀) * sin ((d : ℝ) * θ₀)) /
        ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀)))) := by
  refine normalizedAngleDensity_residue_limit d (by omega) _ θ₀ ?_ hcut ?_
  · have hx : Continuous (fun θ : ℝ => cos (((d - 1 : ℤ) : ℝ) * θ)) :=
      continuous_cos.comp (continuous_const.mul continuous_id)
    have hy : Continuous (fun θ : ℝ => cos ((d : ℝ) * θ)) :=
      continuous_cos.comp (continuous_const.mul continuous_id)
    apply Continuous.continuousAt
    unfold spectralNumerator
    apply continuous_const.mul
    apply continuous_finsetSum
    intro k _
    unfold modePolynomial
    exact continuous_const.mul
      (((U ℝ (k.1 - 1)).continuous.comp hx).mul ((U ℝ (k.2 - 1)).continuous.comp hy))
  · have hm : ((d - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
    have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero hm hn) (cos_ne_zero_of_sin_eq_zero hcut)

end

end MarkovScattering.ChebyshevChamber
