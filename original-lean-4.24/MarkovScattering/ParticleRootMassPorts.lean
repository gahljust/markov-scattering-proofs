import MarkovScattering.ParticleFamilyE8Readout
import MarkovScattering.ParticlePhoton
import Mathlib.Tactic.Ring

/-! A neutral weak-port mass insertion on the two actual E8 half-spin branches.
It exchanges a doublet component and the conjugate of its singlet partner.
Spatial chirality is assigned separately by the Dirac hopping rule. -/

namespace MarkovScattering.ParticleRootMass

open ParticleD5 ParticleFamily.E8

/-- Keep the edited weak port and complement its four spectators. Port 3 is
electrically neutral in the existing sixElectricCharge convention. -/
def partnerSigns (x : Signs) : Signs := fun i => if i = 3 then x i else !(x i)

private theorem partner_even : ∀ x : Spinor, EvenSigns (partnerSigns x.1) := by decide

def partner (x : Spinor) : Spinor := ⟨partnerSigns x.1, partner_even x⟩

theorem partner_involutive : Function.Involutive partner := by
  change ∀ x : Spinor, partner (partner x) = x
  decide

theorem partner_reverses_charge : ∀ x : Spinor,
    sixElectricCharge (partner x) = -sixElectricCharge x ∧
    threeBaryonMinusLepton (partner x) = -threeBaryonMinusLepton x := by decide

theorem partner_exchanges_weak_sectors : ∀ x : Spinor,
    (weak (partner x).1 = 1 ↔ weak x.1 ≠ 1) := by decide

def doubletEnd (x : Spinor) : Spinor := if weak x.1 = 1 then x else partner x

theorem doubletEnd_agrees : ∀ x : Spinor,
    doubletEnd (partner x) = doubletEnd x ∧ weak (doubletEnd x).1 = 1 := by decide

/-- Colour count and electric charge determine the four neutral-Higgs
pair supports without passing a species name to the gate. -/
inductive Channel where
  | up | down | chargedLepton | neutralLepton
  deriving DecidableEq, Repr

def channel (x : Spinor) : Channel :=
  let d := doubletEnd x
  if colour d.1 = 3 then
    if sixElectricCharge d = 0 then .neutralLepton else .chargedLepton
  else
    if 0 < sixElectricCharge d then .up else .down

def chargeSix : Channel → ℤ
  | .up => 4
  | .down => -2
  | .chargedLepton => -6
  | .neutralLepton => 0

theorem channel_charge : ∀ x : Spinor,
    sixElectricCharge (doubletEnd x) = chargeSix (channel x) ∧
    channel (partner x) = channel x := by decide

def colourMultiplicity : Channel → ℕ
  | .up | .down => 3
  | .chargedLepton | .neutralLepton => 1

theorem doublet_multiplicity (c : Channel) :
    (Finset.univ.filter fun x : Spinor => weak x.1 = 1 ∧ channel x = c).card =
      colourMultiplicity c := by cases c <;> decide

abbrev RootPair := (b : Bool) × PhysicalBranch b 2

def rootBits (r : RootPair) : Spinor := spinEquiv r.1 ((spinWithFamilyEquiv r.1) r.2).1

def rootFamily (r : RootPair) : Fin 3 := ((spinWithFamilyEquiv r.1) r.2).2

def atRoot (b : Bool) (x : Spinor) (u : Fin 3) : RootPair :=
  ⟨b, (spinWithFamilyEquiv b).symm ((spinEquiv b).symm x, u)⟩

@[simp] theorem rootBits_at (b : Bool) (x : Spinor) (u : Fin 3) :
    rootBits (atRoot b x u) = x := by simp [rootBits, atRoot]

@[simp] theorem rootFamily_at (b : Bool) (x : Spinor) (u : Fin 3) :
    rootFamily (atRoot b x u) = u := by simp [rootFamily, atRoot]

theorem atRoot_coordinates (r : RootPair) : atRoot r.1 (rootBits r) (rootFamily r) = r := by
  obtain ⟨b,r⟩ := r
  simp [atRoot, rootBits, rootFamily]

/-- Signed charge on the E8 weight itself, in units of 1/6. -/
def rootCharge (r : RootPair) : ℤ := spinGrad r.1 * sixElectricCharge (rootBits r)

theorem rootCharge_cartesian (r : RootPair) :
    let w := d5Cartesian r.1 (((spinWithFamilyEquiv r.1) r.2).1)
    rootCharge r = w 0 + w 1 + w 2 - 3 * w 4 := by
  obtain ⟨b,r⟩ := r
  change spinGrad b * sixElectricCharge (spinEquiv b ((spinWithFamilyEquiv b) r).1) = _
  unfold sixElectricCharge
  simp_rw [spinEquiv_coordinates]
  cases b <;> simp [spinGrad, ParticleFamily.E8D5Data.spinSign2, ParticleFamily.E8D5Data.spinSign3]
  ring

/-- Local mass flip. A family reflection may be selected at the same event. -/
def rootFlip (r : RootPair) (v : Fin 3) : RootPair := atRoot (!r.1) (partner (rootBits r)) v

theorem flip_observations (r : RootPair) (v : Fin 3) :
    rootCharge (rootFlip r v) = rootCharge r ∧
    channel (rootBits (rootFlip r v)) = channel (rootBits r) ∧
    rootFamily (rootFlip r v) = v := by
  have hs : ∀ b : Bool, spinGrad (!b) = -spinGrad b := by decide
  simp [rootCharge, rootFlip, hs, (partner_reverses_charge _).1, (channel_charge _).2, atRoot,
    rootBits, rootFamily]

theorem two_flips (r : RootPair) (v : Fin 3) :
    rootFlip (rootFlip r v) (rootFamily r) = r := by
  change atRoot (!!r.1) (partner (rootBits (atRoot (!r.1) (partner (rootBits r)) v))) _ = r
  rw [rootBits_at, partner_involutive, Bool.not_not, atRoot_coordinates]

end MarkovScattering.ParticleRootMass
