import MarkovScattering.ParticleFamilyE8Vector
import MarkovScattering.ParticlePhotonWeyl
import MarkovScattering.ParticleDiracLine

namespace MarkovScattering.ParticlePhoton.Extra

open ParticleFamily.E8 ParticleD5.Boson
open scoped BigOperators

noncomputable section

/-- Each adjacent colour multiplet has three states per family.
The sign is measured in units of one third of the charge unit. -/
theorem adjacent_colour_charge_count (hand : Bool) :
    let positive := Finset.univ.filter (fun x : VectorBranch hand =>
      e8VectorSector hand x = .colourPartner)
    let negative := Finset.univ.filter (fun x : VectorBranch hand =>
      e8VectorSector hand x = .conjugateColourPartner)
    (positive ×ˢ (Finset.univ : Finset (Fin 3))).card = 9 ∧
    (negative ×ˢ (Finset.univ : Finset (Fin 3))).card = 9 ∧
    (positive.image fun x => threeQ (vectorEquiv hand x).1) = {1} ∧
    (negative.image fun x => threeQ (vectorEquiv hand x).1) = {-1} := by
  dsimp only
  refine ⟨?_, ?_, vector_electric_table hand .colourPartner,
    vector_electric_table hand .conjugateColourPartner⟩
  · rw [Finset.card_product, vector_sector_sizes]
    rfl
  · rw [Finset.card_product, vector_sector_sizes]
    rfl

abbrev Vec := Fin 4 → ℂ

def mink (x y : Vec) : ℂ := x 0*y 0 - x 1*y 1 - x 2*y 2 - x 3*y 3

def incomingMatter : Vec := ![1,0,0,0]
def incomingPhoton : Vec := ![1,0,0,1]
def outgoingPhoton : Vec := ![(1/2), (1/2), 0, 0]
def outgoingMatter : Vec := incomingMatter + incomingPhoton - outgoingPhoton
def crossedIn : Vec := ![0,1,0,0]
def crossedOut : Vec := ![0,0,1,0]

theorem polarized_kinematics :
    mink incomingMatter incomingMatter = 1 ∧ mink outgoingMatter outgoingMatter = 1 ∧
    mink incomingPhoton incomingPhoton = 0 ∧ mink outgoingPhoton outgoingPhoton = 0 ∧
    mink incomingPhoton crossedIn = 0 ∧ mink outgoingPhoton crossedOut = 0 ∧
    mink (incomingMatter + incomingPhoton) (incomingMatter + incomingPhoton) - 1 = 2 ∧
    mink (incomingMatter - outgoingPhoton) (incomingMatter - outgoingPhoton) - 1 = -1 := by
  norm_num [mink,incomingMatter,outgoingMatter,incomingPhoton,outgoingPhoton,crossedIn,
    crossedOut,Pi.add_apply,Pi.sub_apply,Matrix.cons_val_two,Matrix.cons_val_three]

/-- For the scalar species the opposite transported hops add. Their
subtracted second difference gives this centered quadratic symbol. -/
def scalarNearestLink (a p : ℝ) : ℝ := freeSlope (a/2) p ^ 2

theorem scalarNearestLink_cosine {a : ℝ} (ha : a ≠ 0) (p : ℝ) :
    scalarNearestLink a p = (2 - 2 * Real.cos (a*p)) / a^2 := by
  have h : a/2 ≠ 0 := div_ne_zero ha (by norm_num)
  rw [scalarNearestLink, freeSlope_eq_div h]
  have harg : a*p = 2*(a/2*p) := by ring
  rw [harg, Real.cos_two_mul]
  have htrig := Real.sin_sq_add_cos_sq (a*p/2)
  field_simp
  nlinarith

theorem scalarNearestLink_tendsto (p : ℝ) :
    Filter.Tendsto (fun a => scalarNearestLink a p) (nhds 0) (nhds (p^2)) := by
  have h : Continuous (fun a => scalarNearestLink a p) := by
    unfold scalarNearestLink freeSlope
    fun_prop
  simpa [scalarNearestLink, freeSlope] using (h.continuousAt (x := (0 : ℝ))).tendsto

/-- The same local quadratic kinetic term generates both cubic vertices and
the seagull. Unlike the first-order Dirac kernel, the scalar contact survives. -/
theorem scalar_link_quadratic_contact (q x y : ℂ) (p ε ε' : Vec) :
    mink (p-q • (x • ε + y • ε')) (p-q • (x • ε + y • ε')) =
      mink p p - 2*q*x*mink p ε - 2*q*y*mink p ε'
        + q^2*x^2*mink ε ε + q^2*y^2*mink ε' ε'
        + 2*q^2*x*y*mink ε ε' := by
  simp [mink, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The two exchanges and the contact from a supplied quadratic charged
scalar kinetic readout at the fixed right-angle Compton kinematics. -/
def scalarPolarized (q : ℂ) (ε ε' : Vec) : ℂ :=
  q^2 * (2*mink ε ε'
    - mink (2 • incomingMatter + incomingPhoton) ε *
      mink (2 • outgoingMatter + outgoingPhoton) ε' / 2
    - mink (2 • incomingMatter - outgoingPhoton) ε' *
      mink (2 • outgoingMatter - incomingPhoton) ε / (-1))

theorem scalar_crossed_vs_parallel (q : ℂ) :
    scalarPolarized q crossedIn crossedOut = 0 ∧
    scalarPolarized q crossedOut crossedOut = -2*q^2 := by
  norm_num [scalarPolarized,mink,incomingMatter,outgoingMatter,incomingPhoton,outgoingPhoton,
    crossedIn,crossedOut,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Matrix.cons_val_two,
    Matrix.cons_val_three]
  ring

end
end MarkovScattering.ParticlePhoton.Extra
