import MarkovScattering.ParticlePhotonLinkPair
import MarkovScattering.ParticlePhotonPolarization
import MarkovScattering.ParticleDiracLineWeyl

namespace MarkovScattering.ParticlePhoton

noncomputable section

/-- The spatial entries of the same four-orbital Weyl kinetic block. -/
def weylAlpha (j : Fin 3) (r s : Fin 4) : ℂ :=
  ParticleDiracLine.weylSpatial (Pi.single j.succ 1) r s

def axialMomentum (z : ℝ) : Momentum := ![0,0,z]

def axialCircular (z : ℂ × ℂ) : Fin 3 → ℂ := ![z.1,z.2,0]

/-- Both circular photon modes of nonzero axial momentum couple, through
opposite spin-flip entries of the same chirality. The entries are expressed
in the unnormalized circular basis. -/
theorem circular_weyl_couplings (q a p k : ℝ) :
    wilsonVertex (fun j => weylAlpha j 0 1) q a
      (axialMomentum p) (axialMomentum k) (axialCircular circularPlus) = -(2 : ℂ)*q ∧
    wilsonVertex (fun j => weylAlpha j 1 0) q a
      (axialMomentum p) (axialMomentum k) (axialCircular circularMinus) = -(2 : ℂ)*q := by
  have ha (j : Fin 3) : j.succ = ![(1 : Fin 4),2,3] j := by fin_cases j <;> rfl
  have hp (x y z : ℂ) : (![x,y,z] : Fin 3 → ℂ) 2 = z := rfl
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  constructor <;>
    norm_num [wilsonVertex, weylAlpha, ParticleDiracLine.weylSpatial, axialMomentum, axialCircular,
      circularPlus, circularMinus, wilsonFactor, midpointFactor, Fin.sum_univ_three, ha, hp,
      Pi.single_apply, Matrix.cons_val_two, h12, h21] <;>
    ring_nf

/-- The continuum spatial insertion in the Hamiltonian readout. -/
def continuumSpatialInsertion (q : ℝ) (ε : Fin 3 → ℂ) : ParticleDiracLine.SpinMatrix :=
  fun r s => -(q : ℂ) * ∑ j, weylAlpha j r s * ε j

set_option maxHeartbeats 1500000 in
/-- The same partner swap that converts the free kinetic block converts
the inserted photon factor to the covariant gamma matrices. -/
theorem continuumSpatialInsertion_covariant (q : ℝ) (ε : Fin 3 → ℂ) :
    ParticleDiracLine.weylBeta * continuumSpatialInsertion q ε =
      (q : ℂ) • ParticleDiracLine.weylSlash ![0,ε 0,ε 1,ε 2] := by
  have hj (j : Fin 3) : j.succ = ![(1 : Fin 4),2,3] j := by fin_cases j <;> rfl
  have d12 : (1 : Fin 4) ≠ 2 := by decide
  have d13 : (1 : Fin 4) ≠ 3 := by decide
  have d21 : (2 : Fin 4) ≠ 1 := by decide
  have d23 : (2 : Fin 4) ≠ 3 := by decide
  have d31 : (3 : Fin 4) ≠ 1 := by decide
  have d32 : (3 : Fin 4) ≠ 2 := by decide
  ext r s
  fin_cases r <;> fin_cases s <;>
    norm_num [continuumSpatialInsertion, weylAlpha, ParticleDiracLine.weylSpatial,
      ParticleDiracLine.weylBeta, ParticleDiracLine.weylSlash, Matrix.mul_apply, Matrix.smul_apply,
      Fin.sum_univ_three, Fin.sum_univ_succ, Pi.single_apply, hj, Matrix.cons_val_two, Matrix.cons_val_three,
      d12, d13, d21, d23, d31, d32] <;> ring

end
end MarkovScattering.ParticlePhoton
