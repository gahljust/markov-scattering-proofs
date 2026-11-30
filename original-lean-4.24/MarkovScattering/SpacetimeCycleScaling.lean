import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First-order scaling in the cycle continuum limits

The reciprocal site count tends to zero. Applying the differentiability
quotient there gives the scaled sine and hyperbolic tangent limits used by
both the reflected and unreflected cycle operators.
-/

namespace MarkovScattering.Spacetime

open Filter Topology

private theorem cycleSites_scaled_deriv {n : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hpos : ∀ N, 0 < n N)
    {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (h0 : f 0 = 0) :
    Tendsto (fun N => n N * f (n N)⁻¹) atTop (𝓝 a) := by
  have hinv : Tendsto (fun N => (n N)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_inv_atTop_zero.comp hn, tendsto_principal.mpr ?_⟩
    exact Eventually.of_forall fun N => inv_ne_zero (hpos N).ne'
  have hs := h.tendsto_slope_zero.comp hinv
  simpa only [Function.comp_def, zero_add, h0, sub_zero, inv_inv, smul_eq_mul] using hs

theorem cycleSites_mul_sin_tendsto {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hpos : ∀ N, 0 < n N) (p : ℝ) :
    Tendsto (fun N => n N * Real.sin (p / n N)) atTop (𝓝 p) := by
  have hlin : HasDerivAt (fun t : ℝ => p * t) p 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul p
  have hs : HasDerivAt (fun t : ℝ => Real.sin (p * t)) p 0 := by simpa using hlin.sin
  simpa only [div_eq_mul_inv] using cycleSites_scaled_deriv hn hpos hs (by simp)

theorem cycleSites_mul_tanh_tendsto {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hpos : ∀ N, 0 < n N) (β : ℝ) :
    Tendsto (fun N => n N * Real.tanh (β / n N)) atTop (𝓝 β) := by
  have hlin : HasDerivAt (fun t : ℝ => β * t) β 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul β
  have htanh : HasDerivAt (fun t : ℝ => Real.tanh (β * t)) β 0 := by
    simpa [Real.tanh_eq_sinh_div_cosh] using hlin.sinh.div hlin.cosh (by simp)
  simpa only [div_eq_mul_inv] using
    cycleSites_scaled_deriv hn hpos htanh (by simp [Real.tanh_eq_sinh_div_cosh])

theorem cycleSites_mul_sinh_tendsto {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hpos : ∀ N, 0 < n N) (q : ℝ) :
    Tendsto (fun N => n N * Real.sinh (q / n N)) atTop (𝓝 q) := by
  have hlin : HasDerivAt (fun t : ℝ => q * t) q 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul q
  have hs : HasDerivAt (fun t : ℝ => Real.sinh (q * t)) q 0 := by simpa using hlin.sinh
  simpa only [div_eq_mul_inv] using cycleSites_scaled_deriv hn hpos hs (by simp)

theorem cycleSites_mul_cosh_sub_one_tendsto {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hpos : ∀ N, 0 < n N) (q : ℝ) :
    Tendsto (fun N => n N * (Real.cosh (q / n N) - 1)) atTop (𝓝 0) := by
  have hlin : HasDerivAt (fun t : ℝ => q * t) q 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul q
  have hs : HasDerivAt (fun t : ℝ => Real.cosh (q * t) - 1) 0 0 := by
    simpa using hlin.cosh.sub_const 1
  simpa only [div_eq_mul_inv] using cycleSites_scaled_deriv hn hpos hs (by simp)

end MarkovScattering.Spacetime
