import MarkovScattering.ParticleRootMassContrast
import MarkovScattering.ParticleRootMassNeutral
import Mathlib.Tactic.DeriveFintype

/-! An actual E8 weak reflection gives the family-blind charged-current
event. Combining that event with measured family mass turns recovers the
ordinary overlap, separately for quarks and leptons on one finite clock. -/

namespace MarkovScattering.ParticleRootMass

open ParticleD5 ParticleFamily.E8
open scoped Matrix BigOperators

noncomputable section

deriving instance Fintype for Channel

def weakEnd (b : Bool) (x : Spinor) (f : Fin 3) : RootPair :=
  atRoot b (reflect 3 x) f

/-- The original E8 Levi reflection acts on the actual spin branch chart. -/
theorem weakEnd_from_reflection (b : Bool) (x : SpinBranch b) (f : Fin 3) :
    weakEnd b (spinEquiv b x) f = atRoot b (spinEquiv b (leviReflect b 3 x)) f := by
  rw [levi_intertwines]
  rfl

private theorem charge_moves_iff : ∀ (b : Bool) (x : Spinor),
    spinGrad b * sixElectricCharge (reflect 3 x) ≠ spinGrad b * sixElectricCharge x ↔
      weak x.1 = 1 := by decide

def rootWeakReading (b : Bool) (x : Spinor) (U V : Mix) (i j : Fin 3) : ℂ :=
  ∑ f, star (U f i) * (if rootCharge (weakEnd b x f) ≠ rootCharge (atRoot b x f)
    then V (rootFamily (weakEnd b x f)) j else 0)

theorem weak_readout (b : Bool) (x : Spinor) (U V : Mix) (i j : Fin 3) :
    rootWeakReading b x U V i j = if weak x.1 = 1 then chargedCurrent U V i j else 0 := by
  simp only [rootWeakReading, weakEnd, rootFamily_at, rootCharge, rootBits_at]
  change (∑ f, star (U f i) * (if spinGrad b * sixElectricCharge (reflect 3 x) ≠
    spinGrad b * sixElectricCharge x then V f j else 0)) = _
  by_cases h : weak x.1 = 1
  · rw [if_pos h]
    simp only [if_pos ((charge_moves_iff b x).2 h)]
    rfl
  · simp only [if_neg h, if_neg (fun e => h ((charge_moves_iff b x).1 e)), mul_zero, Finset.sum_const_zero]

def leftFrame (quark lepton : Mix) : Channel → Mix
  | .up | .chargedLepton => 1
  | .down => quark
  | .neutralLepton => lepton

/-- A constructive existence result for the twelve Dirac mass positions,
not a numerical prediction: the phase-resolved rest rows vary with M.
Unmarked reflection destinations can be identical in all four channels. -/
theorem all_matter_rows (quark lepton : Mix) (masses : Channel → Fin 3 → ℝ)
    (hq : quarkᴴ*quark = 1) (hl : leptonᴴ*lepton = 1) :
    let U := leftFrame quark lepton
    let M := fun c => massBlock (U c) 1 (masses c)
    (∀ c, (U c)ᴴ * M c = Matrix.diagonal (fun i => (masses c i : ℂ))) ∧
    chargedCurrent (U .up) (U .down) = quark ∧
    chargedCurrent (U .chargedLepton) (U .neutralLepton) = lepton ∧
    ∃ B : ℝ, 0 < B ∧ ∀ c i j,
      (∀ r, 0 ≤ massRates B (M c) i j r) ∧
      (∑ r, massRates B (M c) i j r) = B ∧
      (∑ r, (massRates B (M c) i j r : ℂ)*FourPhase.phase r) = M c i j := by
  dsimp only
  refine ⟨?_, by simp [chargedCurrent, leftFrame], by simp [chargedCurrent, leftFrame], ?_⟩
  · intro c
    have hu : (leftFrame quark lepton c)ᴴ * leftFrame quark lepton c = 1 := by
      cases c <;> simp [leftFrame, hq, hl]
    simpa using diagonal_mass_readout (leftFrame quark lepton c) 1 (masses c) hu (by simp)
  · obtain ⟨B,hB,h⟩ := common_budget (fun c => massBlock (leftFrame quark lepton c) 1 (masses c))
    exact ⟨B,hB,fun c i j => ⟨turnRate_nonneg (h c i j),unmarked_turnRate ..,marked_turnRate ..⟩⟩

/-- Source orientation for the measured W charge: the output charged
lepton and input neutral-lepton frames occur in this order. -/
theorem measured_W_frames (b : Bool) (x : Spinor) (hd : weak x.1 = 1)
    (V : Mix) (i j : Fin 3) : rootWeakReading b x 1 V i j = V i j := by
  rw [weak_readout, if_pos hd]
  simp [chargedCurrent]

end
end MarkovScattering.ParticleRootMass
