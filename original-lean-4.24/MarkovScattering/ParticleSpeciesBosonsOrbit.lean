import MarkovScattering.ParticleSpeciesBosons
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact scalar slice for the one-doublet covariant vacuum response. -/

namespace MarkovScattering.ParticleSpecies.Bosons
noncomputable section
open Matrix
open scoped Matrix

def doubletRadiusSq (u : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0) + Complex.normSq (u 1)

/-- A normalized orientation matrix sending the fixed vacuum to the doublet. -/
def doubletOrientation (u : Fin 2 → ℂ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (↑r : ℂ)⁻¹ • !![star (u 1), u 0; -(star (u 0)), u 1]

theorem orientation_applies (u : Fin 2 → ℂ) {r : ℝ} (hr : r ≠ 0) :
    doubletOrientation u r *ᵥ vacuum r = u := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  funext i
  fin_cases i <;> simp [doubletOrientation, vacuum, mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hc]

private theorem radius_cast (u : Fin 2 → ℂ) (r : ℝ)
    (h : doubletRadiusSq u = r^2) :
    u 0 * star (u 0) + u 1 * star (u 1) = (r : ℂ)^2 := by
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  simpa only [doubletRadiusSq, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.star_def, Complex.mul_conj] using hc

theorem orientation_det (u : Fin 2 → ℂ) {r : ℝ} (hr : r ≠ 0)
    (h : doubletRadiusSq u = r^2) : (doubletOrientation u r).det = 1 := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [det_fin_two]
  simp [doubletOrientation]
  field_simp [hc]
  rw [← radius_cast u r h]
  simp only [Complex.star_def]
  ring

theorem orientation_isometry (u : Fin 2 → ℂ) {r : ℝ} (hr : r ≠ 0)
    (h : doubletRadiusSq u = r^2) :
    (doubletOrientation u r)ᴴ * doubletOrientation u r = 1 := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubletOrientation, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def] <;>
    field_simp [hc]
  all_goals
    have hh := radius_cast u r h
    simp only [Complex.star_def] at hh
    rw [← hh]
    ring

/-- The SU(2) slice has just the nonzero radial norm as an orbit coordinate. -/
theorem doublet_aligns_with_radial_vacuum (u : Fin 2 → ℂ) {r : ℝ} (hr : 0 < r)
    (h : doubletRadiusSq u = r^2) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U.det = 1 ∧ U *ᵥ vacuum r = u :=
  ⟨doubletOrientation u r, orientation_isometry u hr.ne' h,
    orientation_det u hr.ne' h, orientation_applies u hr.ne'⟩

private theorem radius_dot (u : Fin 2 → ℂ) :
    (doubletRadiusSq u : ℂ) = star u ⬝ᵥ u := by
  simp [doubletRadiusSq, dotProduct, Fin.sum_univ_two, Complex.star_def,
    Complex.normSq_eq_conj_mul_self]

theorem radius_preserved (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (u : Fin 2 → ℂ) : doubletRadiusSq (U *ᵥ u) = doubletRadiusSq u := by
  apply Complex.ofReal_injective
  rw [radius_dot, radius_dot, Matrix.star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul,
    hU, Matrix.vecMul_one]

end
end MarkovScattering.ParticleSpecies.Bosons
