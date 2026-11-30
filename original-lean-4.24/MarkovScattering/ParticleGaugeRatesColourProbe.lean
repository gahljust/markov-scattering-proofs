import MarkovScattering.ParticleGaugeRatesProtocol

namespace MarkovScattering.ParticleD5.GaugeRates

open scoped BigOperators

instance : Fintype Sector where
  elems := {.gluon, .u, .xFar, .xNear, .qFar, .qNear, .w, .e}
  complete s := by cases s <;> simp

def noncolourTotal (w : Weights) : ℝ := 3*w.u + 6*w.x + 6*w.q + w.w + w.e

theorem total_from_sectors (w : Weights) :
    (∑ r : FullRoot, w.atSector (sector r)) = 3*w.colour + noncolourTotal w := by
  rw [← Finset.sum_fiberwise' Finset.univ sector w.atSector]
  simp only [Finset.sum_const, positive_root_counts, nsmul_eq_mul]
  change (∑ s ∈ ({.gluon, .u, .xFar, .xNear, .qFar, .qNear, .w, .e} : Finset Sector),
    (pairCount s : ℝ) * w.atSector s) = _
  simp [pairCount, Weights.atSector, noncolourTotal]
  ring

def Weights.Positive (w : Weights) : Prop := ∀ s, 0 < w.atSector s

noncomputable def weightedReflectionWalk (w : Weights) (positive : w.Positive) :
    ParticleWalk.Walk Spinor FullRoot :=
  fullWalk (fun r => w.atSector (sector r)) (fun r => (positive (sector r)).le)
    (Finset.sum_pos (fun r _ => positive (sector r)) (by decide))

private def colourRoot : FullRoot := (⟨(0,1), by decide⟩, false)

def colourStart : Spinor := ⟨fun i => i = 0 ∨ i = 2, by decide⟩

def colourEnd : Spinor := fullReflect colourRoot colourStart

private theorem colourRoot_unique : ∀ r : FullRoot,
    fullReflect r colourStart = colourEnd ↔ r = colourRoot := by
  decide

private theorem colourRoot_sector : sector colourRoot = .gluon := by decide

/-- A prepared transition along a colour difference root reads a normalized
colour reflection rate even when no occupied channel couples to that root. -/
noncomputable def colourProbe (w : Weights) (positive : w.Positive) : ℝ :=
  (weightedReflectionWalk w positive).kernel colourStart colourEnd

theorem colour_probe_formula (w : Weights) (positive : w.Positive) :
    colourProbe w positive = w.colour / (3*w.colour + noncolourTotal w) := by
  unfold colourProbe ParticleWalk.Walk.kernel
  change (∑ r, @ite ℝ (fullReflect r colourStart = colourEnd)
    (Classical.propDecidable _) (w.atSector (sector r)) 0) / ∑ r, w.atSector (sector r) = _
  rw [total_from_sectors]
  simp only [colourRoot_unique, Finset.sum_ite_eq', Finset.mem_univ, if_true, colourRoot_sector,
    Weights.atSector]

theorem colour_weight_from_probe (w : Weights) (positive : w.Positive) :
    w.colour = noncolourTotal w * colourProbe w positive / (1 - 3 * colourProbe w positive) := by
  have hc : 0 < w.colour := positive .gluon
  have hu : 0 < w.u := positive .u
  have hx : 0 < w.x := positive .xNear
  have hq : 0 < w.q := positive .qNear
  have hw : 0 < w.w := positive .w
  have he : 0 < w.e := positive .e
  have hN : 0 < noncolourTotal w := by unfold noncolourTotal; positivity
  have hT : 0 < 3*w.colour + noncolourTotal w := by positivity
  rw [colour_probe_formula]
  have h : 1 - 3 * (w.colour / (3*w.colour + noncolourTotal w)) =
        noncolourTotal w / (3*w.colour + noncolourTotal w) := by
    field_simp [hT.ne']
    ring
  rw [h]
  field_simp [hN.ne', hT.ne']

/-- With a separately prepared colour transition, the signed stationary
root rates and the three calibrated Cartan readings identify the complete
six-weight model, without assuming its total reflection weight. -/
theorem signed_measurements_with_colour_probe
    (w w' : Weights) (pw : w.Positive) (pw' : w'.Positive)
    (v v' : Occupation) (hd : 0 < v.doublet) (hn : 0 < v.neutralPair)
    (ht : 0 ≤ v.weakTriplet)
    (rootReadings : ∀ r, fockReading w v r = fockReading w' v' r)
    (cartanReadings : threeDirections v = threeDirections v')
    (prepared : colourProbe w pw = colourProbe w' pw') :
    w = w' ∧ v = v' := by
  obtain ⟨hu, hx, hq, hw, he, hv⟩ :=
    signed_measurements_except_colour w w' v v' hd hn ht rootReadings cartanReadings
  have hN : noncolourTotal w = noncolourTotal w' := by
    simp only [noncolourTotal, hu, hx, hq, hw, he]
  have hc : w.colour = w'.colour := by
    calc
      _ = noncolourTotal w * colourProbe w pw / (1 - 3 * colourProbe w pw) :=
        colour_weight_from_probe w pw
      _ = _ := by rw [hN, prepared, ← colour_weight_from_probe w' pw']
  exact ⟨by cases w; cases w'; congr, hv⟩

end MarkovScattering.ParticleD5.GaugeRates
