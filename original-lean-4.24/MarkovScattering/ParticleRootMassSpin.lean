import MarkovScattering.ParticleRootMassFamily
import MarkovScattering.ParticleDiracLineWeyl
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! The directional quarter-phase rows, family-changing rest row and the
spin test for the paired E8 matter construction. All three kinetic slopes
are measured on the same four orbitals and preserve the root charge. -/

namespace MarkovScattering.ParticleRootMass

open ParticleDiracLine
open scoped BigOperators

noncomputable section

/-- Orbital order is two singlet/right orbitals, then two doublet/left
orbitals. The signs refer to the spatial Dirac representation. -/
def orbitalRoot (b : Bool) (x : ParticleD5.Spinor) (o : Fin 4) (u : Fin 3) : RootPair :=
  if o < 2 then atRoot (!b) (partner x) u else atRoot b x u

def switchOrbital (o : Fin 4) : Fin 4 := o + 2

theorem orbital_mass_flip (b : Bool) (x : ParticleD5.Spinor) (o : Fin 4) (u v : Fin 3) :
    rootFlip (orbitalRoot b x o u) v = orbitalRoot b x (switchOrbital o) v := by
  have hp := partner_involutive x
  cases b <;> fin_cases o <;> simp [rootFlip, orbitalRoot, switchOrbital, rootBits_at, hp] <;> rfl

def hopOrbital (j : Fin 3) : Fin 4 → Fin 4 :=
  if j=2 then id else ![1,0,3,2]

def hopTurn : Fin 3 → Fin 4 → Fin 4 := ![![0,0,2,2], ![3,1,1,3], ![0,2,2,0]]

def hopRow (j : Fin 3) (o t : Fin 4) (r : Fin 4) : ℝ :=
  if t = hopOrbital j o ∧ r = hopTurn j o then 1 else 0

theorem hopRow_law (j : Fin 3) (o : Fin 4) :
    (∀ t r, 0 ≤ hopRow j o t r) ∧ ∑ t, ∑ r, hopRow j o t r = 1 := by
  constructor
  · intro t r
    simp [hopRow]
    split <;> norm_num
  · simp [hopRow, ite_and]

theorem hop_preserves_root (j : Fin 3) (o : Fin 4) (b : Bool) (x : ParticleD5.Spinor) (u : Fin 3) :
    orbitalRoot b x (hopOrbital j o) u = orbitalRoot b x o u := by
  fin_cases j <;> fin_cases o <;> rfl

/-- Character of the actual directional-hop row. The opposite displacement
adds a half-turn so the same matrix is the normalized momentum slope. -/
def slope (j : Fin 3) : SpinMatrix := fun o t =>
  ∑ r, (hopRow j o t r : ℂ) * FourPhase.phase r

private theorem slope_entry (j : Fin 3) (o t : Fin 4) :
    slope j o t = if t = hopOrbital j o then FourPhase.phase (hopTurn j o) else 0 := by
  by_cases h : t = hopOrbital j o
  · subst t
    simp only [slope, hopRow, true_and, if_true]
    rw [Finset.sum_eq_single (hopTurn j o)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · simp [slope, hopRow, h]

private def explicitSlope : Fin 3 → SpinMatrix := ![
  !![0,1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,-1,0],
  !![0,-Complex.I,0,0; Complex.I,0,0,0; 0,0,0,Complex.I; 0,0,-Complex.I,0],
  !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]]

private theorem slope_eq_explicit (j : Fin 3) : slope j = explicitSlope j := by
  ext o t
  rw [slope_entry]
  fin_cases j <;> fin_cases o <;> fin_cases t <;> rfl

theorem slopes_eq_spatial (p : Momentum) :
    ∑ j : Fin 3, p j.succ • slope j = weylSpatial p := by
  have ht : Fin.succ (2 : Fin 3) = 3 := rfl
  simp_rw [slope_eq_explicit]
  ext o t
  fin_cases o <;> fin_cases t <;>
    norm_num [Fin.sum_univ_succ, Matrix.add_apply, Matrix.smul_apply,
      explicitSlope, weylSpatial, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, ht, sub_eq_add_neg, mul_comm]

abbrev IntegralSpinMatrix := Matrix (Fin 4) (Fin 4) GaussianInt

private def gi : GaussianInt := ⟨0,1⟩

/-- The same signed counts in Gaussian integers, before dividing spin by two. -/
def integralSlope (j : Fin 3) : IntegralSpinMatrix := fun o t =>
  if t = hopOrbital j o then (![1,gi,-1,-gi] : Fin 4 → GaussianInt) (hopTurn j o) else 0

theorem integral_slope_reads (j : Fin 3) (o t : Fin 4) :
    GaussianInt.toComplex (integralSlope j o t) = slope j o t := by
  rw [slope_entry, integralSlope]
  split_ifs
  · generalize hopTurn j o = r
    fin_cases r <;> apply Complex.ext <;> norm_num [gi, GaussianInt.toComplex_def₂, FourPhase.phase, Matrix.cons_val_two, Matrix.cons_val_three]
  · exact map_zero _

def twiceSpin (j : Fin 3) : IntegralSpinMatrix :=
  (-gi) • (integralSlope (j+1) * integralSlope (j+2))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem spin_rotates_slopes : ∀ (a b : Fin 3),
    twiceSpin a * integralSlope b - integralSlope b * twiceSpin a =
      if a=b then 0 else if b=a+1 then (2*gi) • integralSlope (a+2)
        else (-2*gi) • integralSlope (a+1) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem spin_lie_bracket : ∀ a : Fin 3,
    twiceSpin a * twiceSpin (a+1) - twiceSpin (a+1) * twiceSpin a =
      (2*gi) • twiceSpin (a+2) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem spin_casimir :
    ∑ j : Fin 3, twiceSpin j * twiceSpin j = 3 • (1 : IntegralSpinMatrix) := by decide

/-- The mass readout changes orbital partner and applies the measured
family kernel. Its matrix on this wave is the same beta as the free line. -/
def restAction (L : FamilyLaw) (b : Bool) (clock : ℝ) (i u : Fin 3) (o t : Fin 4) : ℝ :=
  ∑ v, L.jump b u v * wave i v * (if t = switchOrbital o then clock else 0)

theorem rest_eq (L : FamilyLaw) (b : Bool) (clock : ℝ) (i u : Fin 3) (o t : Fin 4) :
    (restAction L b clock i u o t : ℂ) =
      ((clock * gain L i * wave i u : ℝ) : ℂ) * weylBeta o t := by
  rw [restAction, ← Finset.sum_mul, L.mode]
  by_cases h : t = switchOrbital o
  · subst t
    fin_cases o <;> simp [switchOrbital, weylBeta] <;> ring
  · have hz : weylBeta o t = 0 := by
      fin_cases o <;> fin_cases t <;> simp_all [switchOrbital, weylBeta]
    simp [h,hz]

end
end MarkovScattering.ParticleRootMass
