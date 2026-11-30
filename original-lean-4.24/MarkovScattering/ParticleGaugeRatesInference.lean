import MarkovScattering.ParticleGaugeRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MarkovScattering.ParticleD5.GaugeRates

structure Occupation where
  doublet : ℝ
  neutralPair : ℝ
  weakTriplet : ℝ

structure Weights where
  colour : ℝ
  u : ℝ
  x : ℝ
  q : ℝ
  w : ℝ
  e : ℝ

def Weights.atSector (w : Weights) : Sector → ℝ
  | .gluon => w.colour
  | .u => w.u
  | .xFar | .xNear => w.x
  | .qFar | .qNear => w.q
  | .w => w.w
  | .e => w.e

def Occupation.response (v : Occupation) (s : Sector) : ℝ :=
  let c := responses s
  c.1 * v.doublet + c.2.1 * v.neutralPair + c.2.2 * v.weakTriplet

/-- The manuscript's mass-squared reading in units of a fixed rate scale.
The pair response, the sector weight and the occupation are distinct inputs. -/
noncomputable def reading (w : Weights) (v : Occupation) (s : Sector) : ℝ :=
  w.atSector s * v.response s / 2

theorem reading_from_reflections (w : Weights) (v : Occupation) (r : FullRoot) :
    reading w v (sector r) = w.atSector (sector r) *
      (vectorRate r * v.doublet + diagonalRate r neutralPartner * v.neutralPair +
        diagonalRate r neutralLepton * v.weakTriplet) / 2 := by
  unfold reading Occupation.response
  rw [← reflection_response_table r]

/-- Two patterns are protected by all three supplied channels, regardless
of the occupations and reflection weights. -/
theorem protected_rates (w : Weights) (v : Occupation) :
    reading w v .gluon = 0 ∧ reading w v .xFar = 0 := by
  simp [reading, Occupation.response, responses]

/-- Matching response vectors force these ratios after dividing out the known
reflection weights. Cross multiplication includes zero-occupation cases. -/
theorem tied_rates (w : Weights) (v : Occupation) :
    w.w * reading w v .xNear = w.x * reading w v .w ∧
    w.u * reading w v .qFar = w.q * reading w v .u ∧
    w.e * reading w v .qNear = w.q * reading w v .e := by
  simp only [reading, Weights.atSector, Occupation.response, responses, Nat.cast_zero, Nat.cast_one]
  constructor
  · ring
  · constructor <;> ring

/-- Three calibrated channels give an injective readout on occupations.
The gains are (2M^2/w) for the (W), (E) and (U) sectors. -/
noncomputable def inverse (wGain eGain uGain : ℝ) : Occupation :=
  ⟨(wGain + eGain - uGain) / 2,
    (eGain + uGain - wGain) / 4, (wGain + uGain - eGain) / 4⟩

theorem recover_occupations (w : Weights) (v : Occupation)
    (hw : w.w ≠ 0) (he : w.e ≠ 0) (hu : w.u ≠ 0) :
    inverse (2 * reading w v .w / w.w) (2 * reading w v .e / w.e)
      (2 * reading w v .u / w.u) = v := by
  cases v
  simp only [inverse, reading, Weights.atSector, Occupation.response, responses,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add, add_zero]
  congr 1 <;> field_simp [hw, he, hu] <;> ring

theorem occupations_identifiable (w : Weights) (v v' : Occupation)
    (hw : w.w ≠ 0) (he : w.e ≠ 0) (hu : w.u ≠ 0)
    (wReading : reading w v .w = reading w v' .w)
    (eReading : reading w v .e = reading w v' .e)
    (uReading : reading w v .u = reading w v' .u) : v = v' := by
  rw [← recover_occupations w v hw he hu, ← recover_occupations w v' hw he hu,
    wReading, eReading, uReading]

/-- The triangle inequalities precisely describe which normalized (W,E,U)
readings are compatible with nonnegative occupations. -/
theorem response_cone (a b c : ℝ) :
    (∃ v : Occupation, 0 ≤ v.doublet ∧ 0 ≤ v.neutralPair ∧ 0 ≤ v.weakTriplet ∧
      v.response .w = a ∧ v.response .e = b ∧ v.response .u = c) ↔
    c ≤ a + b ∧ a ≤ b + c ∧ b ≤ a + c := by
  simp only [Occupation.response, responses, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, zero_add, add_zero]
  constructor
  · rintro ⟨v, hd, hn, ht, hw, he, hu⟩
    norm_num at hw he hu
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨inverse a b c, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [inverse] <;> norm_num <;> linarith

def uniformWeights : Weights := ⟨1,1,1,1,1,1⟩

noncomputable def alternativeWeights : Weights := ⟨8/3,1/2,1,1/2,1,1/2⟩

def unitOccupations : Occupation := ⟨1,1,1⟩

noncomputable def alternativeOccupations : Occupation := ⟨1/2,11/4,5/4⟩

/-- Even with the (W) and (X) weights held fixed, an unknown (U,Q,E)
calibration can conceal changes to the relative occupations. -/
theorem unknown_weight_alias :
    (∀ s, reading uniformWeights unitOccupations s =
      reading alternativeWeights alternativeOccupations s) ∧
    uniformWeights.w = alternativeWeights.w ∧ uniformWeights.x = alternativeWeights.x ∧
    unitOccupations.neutralPair / unitOccupations.doublet ≠
      alternativeOccupations.neutralPair / alternativeOccupations.doublet := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro s
    cases s <;> norm_num [reading, uniformWeights, alternativeWeights,
      Occupation.response, responses, Weights.atSector, unitOccupations, alternativeOccupations]
  · norm_num [unitOccupations, alternativeOccupations]

end MarkovScattering.ParticleD5.GaugeRates
