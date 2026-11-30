import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The explicit massive Dirac kinetic matrix, numerator and inverse in
signature (+---), in the four-component Dirac representation. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix

noncomputable section

abbrev Momentum := Fin 4 → ℂ
abbrev Spinor := Fin 4 → ℂ
abbrev SpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

def minkowskiSquare (p : Momentum) : ℂ := p 0^2-p 1^2-p 2^2-p 3^2

/-- γ⁰ p⁰−γ¹ p¹−γ² p²−γ³ p³ in the Dirac basis. -/
def slash (p : Momentum) : SpinMatrix :=
  !![p 0,0,-p 3,-p 1+Complex.I*p 2;
      0,p 0,-p 1-Complex.I*p 2,p 3;
      p 3,p 1-Complex.I*p 2,-p 0,0;
      p 1+Complex.I*p 2,-p 3,0,-p 0]

theorem slash_add (p k : Momentum) : slash (p+k) = slash p + slash k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slash,Matrix.add_apply,Pi.add_apply] <;> ring

theorem slash_smul (a : ℂ) (p : Momentum) : slash (a • p) = a • slash p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slash,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem slash_square (p : Momentum) : slash p * slash p = minkowskiSquare p • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [slash,minkowskiSquare,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
    <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def freeKinetic (p : Momentum) (m : ℂ) : SpinMatrix := slash p-m • 1

def freeNumerator (p : Momentum) (m : ℂ) : SpinMatrix := slash p+m • 1

def virtuality (p : Momentum) (m : ℂ) : ℂ := minkowskiSquare p-m^2

def freePropagator (p : Momentum) (m : ℂ) : SpinMatrix :=
  (virtuality p m)⁻¹ • freeNumerator p m

theorem kinetic_shift (p k : Momentum) (m : ℂ) :
    freeKinetic (p+k) m - freeKinetic p m = slash k := by
  rw [freeKinetic,freeKinetic,slash_add]
  abel

theorem kinetic_mul_numerator (p : Momentum) (m : ℂ) :
    freeKinetic p m * freeNumerator p m = virtuality p m • 1 := by
  simp only [freeKinetic,freeNumerator,virtuality,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,slash_square,smul_sub,smul_smul,pow_two,sub_smul]
  abel

theorem numerator_mul_kinetic (p : Momentum) (m : ℂ) :
    freeNumerator p m * freeKinetic p m = virtuality p m • 1 := by
  simp only [freeKinetic,freeNumerator,virtuality,Matrix.add_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,slash_square,smul_add,smul_smul,pow_two,sub_smul]
  abel

/-- The ordinary numerator over the scalar virtuality is a two-sided inverse
at regular internal momenta. -/
theorem freePropagator_inverse (p : Momentum) (m : ℂ) (h : virtuality p m ≠ 0) :
    freeKinetic p m * freePropagator p m = 1 ∧ freePropagator p m * freeKinetic p m = 1 := by
  constructor
  · rw [freePropagator,Matrix.mul_smul,kinetic_mul_numerator,smul_smul,inv_mul_cancel₀ h,one_smul]
  · rw [freePropagator,Matrix.smul_mul,numerator_mul_kinetic,smul_smul,inv_mul_cancel₀ h,one_smul]

/-- On the mass shell, the numerator produces an incoming on-shell spinor.
An outgoing row is obtained by the same numerator on the right. -/
theorem numerator_on_shell (p : Momentum) (m : ℂ) (h : virtuality p m = 0) (u v : Spinor) :
    freeKinetic p m *ᵥ (freeNumerator p m *ᵥ u) = 0 ∧
      (v ᵥ* freeNumerator p m) ᵥ* freeKinetic p m = 0 := by
  rw [Matrix.mulVec_mulVec,Matrix.vecMul_vecMul,kinetic_mul_numerator,numerator_mul_kinetic,h]
  simp

end
end MarkovScattering.ParticleDiracLine
