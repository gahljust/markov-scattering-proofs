import MarkovScattering.ParticleSpeciesBosonsOrbit

/-! Residual electromagnetic charges and mass-scale identifiability for the
common quadratic doublet response. -/

namespace MarkovScattering.ParticleSpecies.Bosons
noncomputable section
open Matrix
open scoped Matrix

/-- The diagonal SU(2) lift of a residual U(1) transformation. The
hypercharge phase multiplying it on the doublet is q. -/
def residualLift (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![q,0;0,star q]

def wPlusGenerator : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]

def wMinusGenerator : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;1,0]

def weakNeutralGenerator : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]

theorem residual_fixes_vacuum (q : ℂ) (r : ℝ) (hq : q*star q = 1) :
    q • (residualLift q *ᵥ vacuum r) = vacuum r := by
  funext i
  fin_cases i
  · simp [residualLift, vacuum]
  · simp [residualLift, vacuum]
    simp only [Complex.star_def] at hq
    calc
      _ = (q * (starRingEnd ℂ) q) * (r : ℂ) := by ring
      _ = _ := by rw [hq, one_mul]

/-- Conjugation by the residual lift gives opposite electromagnetic phases
to the two W directions and leaves the neutral gauge generator fixed. -/
theorem residual_charged_actions (q : ℂ) (hq : q*star q = 1) :
    residualLift q * wPlusGenerator * (residualLift q)ᴴ = q^2 • wPlusGenerator ∧
    residualLift q * wMinusGenerator * (residualLift q)ᴴ = (star q)^2 • wMinusGenerator ∧
    residualLift q * weakNeutralGenerator * (residualLift q)ᴴ = weakNeutralGenerator := by
  have h' : star q * q = 1 := by rwa [mul_comm]
  simp only [Complex.star_def] at hq h'
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [residualLift, wPlusGenerator, wMinusGenerator, weakNeutralGenerator,
      Matrix.mul_apply, Fin.sum_univ_two, pow_two, hq, h']

/-- Once the radial norm is measured, the three massive quadratic responses
recover the three real coupling strengths in the given normalization. -/
theorem recover_squared_couplings (g gp coupling : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (2*chargedMassSq g r/r^2,
      2*(neutralMassSq g gp r-chargedMassSq g r)/r^2,
      radialMassSq coupling r/(4*r^2)) = (g^2,gp^2,coupling) := by
  simp only [chargedMassSq, neutralMassSq, radialMassSq, Prod.mk.injEq]
  constructor
  · field_simp [hr]
  constructor
  · field_simp [hr]
    ring
  · field_simp [hr]

/-- Pole masses alone leave a genuine scale alias. Scaling the vacuum
radius and compensating the couplings preserves all three masses. -/
theorem unmeasured_vacuum_alias (g gp r coupling : ℝ) {t : ℝ} (ht : t ≠ 0) :
    chargedMassSq (g/t) (t*r) = chargedMassSq g r ∧
      neutralMassSq (g/t) (gp/t) (t*r) = neutralMassSq g gp r ∧
      radialMassSq (coupling/t^2) (t*r) = radialMassSq coupling r := by
  unfold chargedMassSq neutralMassSq radialMassSq
  refine ⟨?_,?_,?_⟩ <;> field_simp [ht]

end
end MarkovScattering.ParticleSpecies.Bosons
