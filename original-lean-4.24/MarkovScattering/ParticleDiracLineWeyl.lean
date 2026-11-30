import MarkovScattering.ParticleDiracLineGauge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Matching the paired-Weyl hopping and partner swap convention used by
the local particle chain to the four-component Dirac representation. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix
noncomputable section

/-- Block Hadamard, with normalization kept in its inverse. -/
def toWeyl : SpinMatrix := !![1,0,1,0;0,1,0,1;1,0,-1,0;0,1,0,-1]

def fromWeyl : SpinMatrix := (1/2 : ℂ) • toWeyl

theorem toWeyl_fromWeyl : toWeyl*fromWeyl = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fromWeyl,toWeyl,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem fromWeyl_toWeyl : fromWeyl*toWeyl = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fromWeyl,toWeyl,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

def weylBeta : SpinMatrix := !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0]

def weylSpatial (p : Momentum) : SpinMatrix :=
  !![p 3,p 1-Complex.I*p 2,0,0;
      p 1+Complex.I*p 2,-p 3,0,0;
      0,0,-p 3,-p 1+Complex.I*p 2;
      0,0,-p 1-Complex.I*p 2,p 3]

def weylHamiltonian (p : Momentum) (m : ℂ) : SpinMatrix :=
  weylSpatial p + m • weylBeta

def weylSlash (p : Momentum) : SpinMatrix :=
  !![0,0,p 0+p 3,p 1-Complex.I*p 2;
      0,0,p 1+Complex.I*p 2,p 0-p 3;
      p 0-p 3,-p 1+Complex.I*p 2,0,0;
      -p 1-Complex.I*p 2,p 0+p 3,0,0]

theorem weylSlash_from_hopping (p : Momentum) :
    weylBeta * (p 0 • (1 : SpinMatrix) - weylSpatial p) = weylSlash p := by
  rw [Matrix.mul_sub,Matrix.mul_smul,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [weylSlash,weylBeta,weylSpatial,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem weylSlash_eq (p : Momentum) : weylSlash p = toWeyl * slash p * fromWeyl := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [weylSlash,weylBeta,weylSpatial,toWeyl,fromWeyl,slash,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.vecMul,dotProduct] <;> ring

theorem weylBeta_square : weylBeta * weylBeta = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [weylBeta,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

/-- The local Hamiltonian kinetic matrix becomes the same covariant Dirac
matrix after the Weyl partner swap and change of orbital basis. -/
theorem weylKinetic_eq (p : Momentum) (m : ℂ) :
    weylBeta * (p 0 • (1 : SpinMatrix) - weylHamiltonian p m) =
      toWeyl * freeKinetic p m * fromWeyl := by
  have h : weylBeta * (p 0 • (1 : SpinMatrix) - weylHamiltonian p m) = weylSlash p - m • 1 := by
    unfold weylHamiltonian
    rw [sub_add_eq_sub_sub,Matrix.mul_sub (M := weylBeta) _ (m • weylBeta),
      Matrix.mul_smul,weylBeta_square,weylSlash_from_hopping]
  rw [h,weylSlash_eq,freeKinetic]
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,toWeyl_fromWeyl]

/-- The local photon insertion has the same basis change as the free
kinetic matrix. This is the continuum minimal Dirac insertion. -/
theorem weylInsertion_eq (p k : Momentum) (m : ℂ) :
    weylBeta * ((p+k) 0 • (1 : SpinMatrix) - weylHamiltonian (p+k) m) -
      weylBeta * (p 0 • (1 : SpinMatrix) - weylHamiltonian p m) = weylSlash k := by
  rw [weylKinetic_eq,weylKinetic_eq,← Matrix.sub_mul,← Matrix.mul_sub,kinetic_shift,weylSlash_eq]

/-- The inverse of the decoded Weyl Hamiltonian, with the partner swap
on its right, is precisely the covariant free propagator in those orbitals. -/
theorem weylHamiltonian_resolvent (p : Momentum) (m : ℂ) (h : virtuality p m ≠ 0) :
    ((p 0 • (1 : SpinMatrix) - weylHamiltonian p m)⁻¹) * weylBeta =
      toWeyl * freePropagator p m * fromWeyl := by
  let Q := p 0 • (1 : SpinMatrix) - weylHamiltonian p m
  let W := toWeyl * freePropagator p m * fromWeyl
  have hw : (weylBeta * Q) * W = 1 := by
    change (weylBeta * (p 0 • (1 : SpinMatrix) - weylHamiltonian p m)) * W = 1
    rw [weylKinetic_eq]
    change (toWeyl * freeKinetic p m * fromWeyl) * (toWeyl * freePropagator p m * fromWeyl) = 1
    calc
      _ = toWeyl * (freeKinetic p m * (fromWeyl * toWeyl) * freePropagator p m) * fromWeyl := by
        simp only [mul_assoc]
      _ = _ := by rw [fromWeyl_toWeyl,mul_one,(freePropagator_inverse p m h).1,mul_one,toWeyl_fromWeyl]
  have hQ : Q * (W * weylBeta) = 1 := by
    calc
      _ = ((weylBeta * weylBeta)*Q)*(W*weylBeta) := by rw [weylBeta_square,one_mul]
      _ = weylBeta * ((weylBeta * Q) * W) * weylBeta := by simp only [mul_assoc]
      _ = _ := by rw [hw,mul_one,weylBeta_square]
  change Q⁻¹ * weylBeta = W
  rw [Matrix.inv_eq_right_inv hQ,mul_assoc,weylBeta_square,mul_one]

end
end MarkovScattering.ParticleDiracLine
