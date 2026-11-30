import MarkovScattering.TelegraphInterface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact stationary transfer on one lattice site

The seam coordinates are the right-moving amplitude at the site and the
left-moving amplitude at its preceding site. Stationary coin equations give
the transfer with these two coordinates before taking any scaling limit.
-/

namespace MarkovScattering.Spacetime

open Complex

/-- The stationary coin equations and the seam transfer are equivalent. -/
theorem telegraphLattice_transfer {a b : ℝ} (ha : a ≠ 0)
    (hCoin : a ^ 2 + b ^ 2 = 1) {lam z : ℂ} (hlam : lam ≠ 0) (hz : normSq z = 1)
    (p mPrev pNext m : ℂ) :
    (lam * pNext = (a : ℂ) * p - I * (b : ℂ) * star z * m ∧
      lam * mPrev = (a : ℂ) * m - I * (b : ℂ) * z * p) ↔
    (pNext = (lam⁻¹ * p - I * (b : ℂ) * star z * mPrev) / (a : ℂ) ∧
      m = (I * (b : ℂ) * z * p + lam * mPrev) / (a : ℂ)) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hCoinC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hCoin
  have hzC : star z * z = 1 := by
    change (starRingEnd ℂ) z * z = 1
    rw [← normSq_eq_conj_mul_self, hz, ofReal_one]
  have hDet : (a : ℂ) ^ 2 - I ^ 2 * (b : ℂ) ^ 2 * (star z * z) = 1 := by
    rw [I_sq, hzC, mul_one, neg_one_mul, sub_neg_eq_add, hCoinC]
  rw [eq_div_iff haC, eq_div_iff haC]
  have hInv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (mul_left_cancel₀ hlam)
      linear_combination (a : ℂ) * h₁ + I * (b : ℂ) * star z * h₂ +
        p * hDet - p * hInv
    · linear_combination -h₂
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (mul_left_cancel₀ haC)
      linear_combination lam * h₁ + I * (b : ℂ) * star z * h₂ +
        p * hInv - p * hDet
    · linear_combination -h₂

/-- The exact lattice shell uses `sin ω` as energy and `a sin k` as momentum. -/
theorem telegraphLattice_shell {a b k ω : ℝ}
    (hCoin : a ^ 2 + b ^ 2 = 1) (hDisp : Real.cos ω = a * Real.cos k) :
    Real.sin ω ^ 2 = (a * Real.sin k) ^ 2 + b ^ 2 := by
  have hω := Real.sin_sq_add_cos_sq ω
  rw [hDisp] at hω
  linear_combination hω - a ^ 2 * Real.sin_sq_add_cos_sq k - hCoin

/-- On the positive shell the two forms of the seam mode ratio agree. -/
theorem telegraphLattice_modeRatio {a b k ω : ℝ}
    (hb : b ≠ 0) (hSum : Real.sin ω + a * Real.sin k ≠ 0)
    (hCoin : a ^ 2 + b ^ 2 = 1) (hDisp : Real.cos ω = a * Real.cos k) :
    (Real.sin ω - a * Real.sin k) / b = b / (Real.sin ω + a * Real.sin k) := by
  apply (div_eq_div_iff hb hSum).2
  linear_combination telegraphLattice_shell hCoin hDisp

/-- The exact seam reflectivity uses the lattice momentum, with the closed
two-turn phase read in the same way as in the continuum matching formula. -/
theorem telegraphLattice_reflectivity {a b k ω : ℝ} (hb : 0 < b)
    (hk : 0 < a * Real.sin k) (hω : 0 < Real.sin ω)
    (hCoin : a ^ 2 + b ^ 2 = 1) (hDisp : Real.cos ω = a * Real.cos k)
    {z : ℂ} (hz : normSq z = 1) :
    normSq (telegraphInterfaceReflection (b / (Real.sin ω + a * Real.sin k)) z) =
      b ^ 2 * (1 + (-z).re) / (2 * (a * Real.sin k) ^ 2 + b ^ 2 * (1 + (-z).re)) :=
  telegraphInterface_massShell_reflectivity hb hk hω (telegraphLattice_shell hCoin hDisp) hz

end MarkovScattering.Spacetime
