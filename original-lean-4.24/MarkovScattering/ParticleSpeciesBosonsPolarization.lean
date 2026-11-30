import MarkovScattering.ParticleSpeciesBosonsOrbit

/-! Quadratic polarization tests at nonzero spatial momentum. The temporal
Schur complement fixes the Proca denominator, and the massless gauge orbit
removes the longitudinal direction. Axial phases use a specified quarter
rotation, rather than assigning spin from a mass alone. -/

namespace MarkovScattering.ParticleSpecies.Bosons

open Matrix
noncomputable section

abbrev Spatial := Fin 3 → ℝ

def spatialNormSq (k : Spatial) : ℝ := k ⬝ᵥ k

def outer (k : Spatial) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => k i * k j

/-- The temporal quadratic form after integrating the time component. -/
def temporalSchur (massSq : ℝ) (k : Spatial) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (massSq + spatialNormSq k)⁻¹ • outer k

def spatialProca (massSq : ℝ) (k : Spatial) : Matrix (Fin 3) (Fin 3) ℝ :=
  (massSq + spatialNormSq k) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - outer k

theorem same_proca_denominator (massSq : ℝ) (k : Spatial)
    (h : massSq + spatialNormSq k ≠ 0) :
    spatialProca massSq k = (massSq + spatialNormSq k) • temporalSchur massSq k := by
  ext i j
  simp only [spatialProca, temporalSchur, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp [h]

private theorem outer_action (k v : Spatial) :
    outer k *ᵥ v = (k ⬝ᵥ v) • k := by
  funext i
  simp only [outer, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem schur_transverse (massSq : ℝ) (k v : Spatial) (h : k ⬝ᵥ v = 0) :
    temporalSchur massSq k *ᵥ v = v := by
  rw [temporalSchur, sub_mulVec, one_mulVec, smul_mulVec, outer_action, h, zero_smul, smul_zero, sub_zero]

theorem schur_longitudinal (massSq : ℝ) (k : Spatial) (h : massSq + spatialNormSq k ≠ 0) :
    temporalSchur massSq k *ᵥ k = (massSq / (massSq + spatialNormSq k)) • k := by
  rw [temporalSchur, sub_mulVec, one_mulVec, smul_mulVec, outer_action]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change k i - (massSq + spatialNormSq k)⁻¹ * (spatialNormSq k * k i) = _
  field_simp [h]
  ring

theorem longitudinal_proca_positive (massSq : ℝ) (k : Spatial) (hm : 0 < massSq) :
    0 < massSq / (massSq + spatialNormSq k) := by
  apply div_pos hm
  apply add_pos_of_pos_of_nonneg hm
  unfold spatialNormSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)

theorem massless_gauge_direction (k : Spatial) (hk : spatialNormSq k ≠ 0) :
    temporalSchur 0 k *ᵥ k = 0 := by
  rw [schur_longitudinal 0 k (by simpa using hk)]
  simp

/-- Each transverse representative is uniquely a two-coordinate vector
when the momentum is aligned with the third axis. -/
theorem aligned_transverse {p : ℝ} (hp : p ≠ 0) (v : Spatial) :
    (![0,0,p] : Spatial) ⬝ᵥ v = 0 ↔ v 2 = 0 := by
  simp [dotProduct, Fin.sum_univ_succ, mul_eq_zero, hp]

def transverseChart : (Fin 2 → ℝ) ≃ {v : Spatial // v 2 = 0} where
  toFun u := ⟨![u 0,u 1,0], by simp⟩
  invFun v := ![v.1 0,v.1 1]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact v.2.symm

/-- A fixed axial quarter rotation on spatial complex wave components. -/
def quarterAxial : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,-1,0;1,0,0;0,0,1]

def circularPlus : Fin 3 → ℂ := ![1,Complex.I,0]

def circularMinus : Fin 3 → ℂ := ![1,-Complex.I,0]

def longitudinal : Fin 3 → ℂ := ![0,0,1]

/-- The axial quarter rotation has opposite helicity phases on the two
transverse combinations, and fixes the massive longitudinal component. -/
theorem axial_phases :
    quarterAxial *ᵥ circularPlus = (-Complex.I) • circularPlus ∧
    quarterAxial *ᵥ circularMinus = Complex.I • circularMinus ∧
    quarterAxial *ᵥ longitudinal = longitudinal := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [quarterAxial, circularPlus, circularMinus, longitudinal,
      mulVec, dotProduct, Fin.sum_univ_succ, Complex.I_mul_I]

end
end MarkovScattering.ParticleSpecies.Bosons
