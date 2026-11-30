import MarkovScattering.ParticleDiracLineWeyl

/-! Explicit external positive-energy spin preparations and the physical
Dirac adjoint for real massive four-momenta. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix
noncomputable section

private theorem spinIdentity_eq : (1 : SpinMatrix) = !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

def diracAdjoint (u : Spinor) : Spinor :=
  ![star (u 0),star (u 1),-star (u 2),-star (u 3)]

def realMomentum (p : Fin 4 → ℝ) : Momentum := fun i => p i

/-- The real covariant Dirac matrix is self-adjoint in the Dirac pairing,
so the adjoint of an outgoing on-shell column is the required row. -/
theorem adjoint_kinetic (p : Fin 4 → ℝ) (m : ℝ) (u : Spinor) :
    diracAdjoint (freeKinetic (realMomentum p) m *ᵥ u) =
      diracAdjoint u ᵥ* freeKinetic (realMomentum p) m := by
  have hs : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  funext x
  fin_cases x <;>
    norm_num [diracAdjoint,freeKinetic,realMomentum,slash,Matrix.mulVec,Matrix.vecMul,
      dotProduct,Fin.sum_univ_succ,spinIdentity_eq,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
      Complex.star_def,hs] <;> ring

theorem adjoint_on_shell (p : Fin 4 → ℝ) (m : ℝ) (u : Spinor)
    (h : freeKinetic (realMomentum p) m *ᵥ u = 0) :
    diracAdjoint u ᵥ* freeKinetic (realMomentum p) m = 0 := by
  rw [← adjoint_kinetic,h]
  funext i
  fin_cases i <;> simp [diracAdjoint]

/-- Standard upper-component normalization, with an arbitrary two-spinor
for the desired external polarization. -/
def externalSpinor (p : Momentum) (m : ℂ) (χ : Fin 2 → ℂ) : Spinor :=
  (p 0+m)⁻¹ • (freeNumerator p m *ᵥ ![χ 0,χ 1,0,0])

theorem externalSpinor_on_shell (p : Momentum) (m : ℂ) (χ : Fin 2 → ℂ)
    (h : virtuality p m = 0) :
    freeKinetic p m *ᵥ externalSpinor p m χ = 0 := by
  unfold externalSpinor
  rw [Matrix.mulVec_smul,(numerator_on_shell p m h _ 0).1,smul_zero]

theorem externalSpinor_upper (p : Momentum) (m : ℂ) (χ : Fin 2 → ℂ)
    (h : p 0+m ≠ 0) (i : Fin 2) :
    externalSpinor p m χ (Fin.castLE (by decide : 2 ≤ 4) i) = χ i := by
  have h0 : Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2) = 0 := rfl
  have h1 : Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2) = 1 := rfl
  fin_cases i <;>
    norm_num [externalSpinor,freeNumerator,slash,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      spinIdentity_eq,Pi.smul_apply,smul_eq_mul,h0,h1]
    <;> rw [← mul_assoc,inv_mul_cancel₀ h,one_mul]

end
end MarkovScattering.ParticleDiracLine
