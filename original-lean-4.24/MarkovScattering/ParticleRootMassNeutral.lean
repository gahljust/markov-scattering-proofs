import MarkovScattering.ParticleRootMassPorts
import Mathlib.Data.Real.Sqrt
import MarkovScattering.ParticleSpeciesBosonsCharge

/-! The massless direction of the doublet vacuum fixes the charge that the
Dirac root sees. On the two ends of a neutral Higgs flip the photon currents
agree while the massive neutral current can distinguish the spatial hands. -/

namespace MarkovScattering.ParticleRootMass

open ParticleD5 ParticleFamily.E8
open ParticleSpecies.Bosons
noncomputable section

def twiceWeak (x : Spinor) : ℤ := (minus (x.1 4) : ℤ) - (minus (x.1 3) : ℤ)

theorem electric_from_weak : ∀ x : Spinor,
    sixElectricCharge x = 3 * twiceWeak x + sixHypercharge x := by decide

theorem singlet_after_doublet : ∀ x : Spinor, weak x.1 = 1 →
    twiceWeak (partner x) = 0 ∧ (twiceWeak x = 1 ∨ twiceWeak x = -1) := by decide

theorem charged_weak_partner : ∀ x : Spinor,
    (weak x.1 = 1 → sixElectricCharge (reflect 3 x) =
      sixElectricCharge x - 6*twiceWeak x) ∧
    (weak x.1 ≠ 1 → reflect 3 x = x) := by decide

def t3 (r : RootPair) : ℝ := (spinGrad r.1 : ℝ) * (twiceWeak (rootBits r) : ℝ) / 2

def hyper (r : RootPair) : ℝ := (spinGrad r.1 : ℝ) * (sixHypercharge (rootBits r) : ℝ) / 6

def qEM (r : RootPair) : ℝ := (rootCharge r : ℝ) / 6

theorem same_charge_chart (r : RootPair) : qEM r = t3 r + hyper r := by
  simp [qEM, rootCharge, electric_from_weak, t3, hyper]
  ring

def fieldNorm (g gp : ℝ) : ℝ := Real.sqrt (g^2+gp^2)

def emUnit (g gp : ℝ) : ℝ := g*gp/fieldNorm g gp

def neutralCurrent (g gp : ℝ) (r : RootPair) (w : WeakField) : ℝ :=
  g*t3 r*w 2 + gp*hyper r*w 3

theorem photon_reads_root (g gp : ℝ) (r : RootPair) :
    neutralCurrent g gp r (photonAxis g gp) / fieldNorm g gp = emUnit g gp * qEM r := by
  rw [same_charge_chart]
  simp [neutralCurrent, photonAxis, emUnit]
  ring

theorem z_reads_root (g gp : ℝ) (r : RootPair) :
    neutralCurrent g gp r (zAxis g gp) =
      (g^2+gp^2)*t3 r-gp^2*qEM r := by
  rw [same_charge_chart]
  simp [neutralCurrent, zAxis]
  ring

theorem photon_agrees_on_flip (g gp : ℝ) (r : RootPair) (v : Fin 3) :
    neutralCurrent g gp (rootFlip r v) (photonAxis g gp) / fieldNorm g gp =
      neutralCurrent g gp r (photonAxis g gp) / fieldNorm g gp := by
  rw [photon_reads_root, photon_reads_root]
  simp only [qEM, (flip_observations r v).1]

theorem z_separates_hands (g gp : ℝ) (r : RootPair) (v : Fin 3)
    (hd : weak (rootBits r).1 = 1) :
    neutralCurrent g gp r (zAxis g gp) - neutralCurrent g gp (rootFlip r v) (zAxis g gp) =
      (g^2+gp^2)*t3 r := by
  have hz : t3 (rootFlip r v) = 0 := by simp [t3, rootFlip, (singlet_after_doublet _ hd).1]
  simp only [z_reads_root, qEM, hz, (flip_observations r v).1]
  ring

/-- Measure the vacuum norm and both vector gaps in this quadratic model.
Their combination predicts the electromagnetic coupling strength. -/
theorem em_strength_from_poles (g gp r : ℝ) (hr : r ≠ 0) (hg : 0 < g^2+gp^2) :
    (emUnit g gp)^2 = 2*chargedMassSq g r/r^2 *
       (1-chargedMassSq g r/neutralMassSq g gp r) := by
  have hs := Real.sq_sqrt hg.le
  rw [emUnit, div_pow, fieldNorm, hs]
  unfold chargedMassSq neutralMassSq
  field_simp [hr,hg.ne']
  ring

/-- Within a rest gate linear in the neutral radial field, the same gap
calibrates the single radial insertion. The field is r + h/√2. -/
theorem radial_mass_response (r h y : ℝ) (hr : r ≠ 0) :
    (r+h/Real.sqrt 2)*y - r*y = h*(r*y)/(Real.sqrt 2*r) := by
  field_simp [hr, Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  ring

end
end MarkovScattering.ParticleRootMass
