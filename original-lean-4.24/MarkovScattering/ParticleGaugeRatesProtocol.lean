import MarkovScattering.ParticleGaugeRatesCartan
import MarkovScattering.ParticleGaugeRatesStationary

namespace MarkovScattering.ParticleD5.GaugeRates

open scoped BigOperators

def totalWeightCoordinate (p : SpinorPair) (j : Fin 5) : ℤ :=
  twiceWeight p.1.1 j + twiceWeight p.2.1 j

/-- Each equal-spinor pair is the sole ordered state in its total-weight
sector. Both orientations of a root cannot act on the same input, so the
exchange term also vanishes on that sector. -/
theorem frozen_diagonal (x : Spinor) (p : SpinorPair)
    (same : totalWeightCoordinate p = totalWeightCoordinate (x,x)) : p = (x,x) := by
  have bit (a b c : Bool) :
      ((if a then -1 else 1 : ℤ) + (if b then -1 else 1)) =
        ((if c then -1 else 1) + (if c then -1 else 1)) → a = c ∧ b = c := by
    cases a <;> cases b <;> cases c <;> decide
  have eq (j : Fin 5) : p.1.1 j = x.1 j ∧ p.2.1 j = x.1 j :=
    bit _ _ _ (congrFun same j)
  exact Prod.ext (Subtype.ext (funext fun j => (eq j).1))
    (Subtype.ext (funext fun j => (eq j).2))

theorem frozen_exchange_terms (x : Spinor) (r : FullRoot) :
    fockCoefficient r true x * fockCoefficient r false x = 0 := by
  cases h : x.1 r.1.1.1 <;> simp [fockCoefficient, h]

theorem diagonal_unit_norm (x : Spinor) : squaredNorm (deltaAmplitude x) = 1 := by
  unfold squaredNorm
  rw [Finset.sum_eq_single (x,x)]
  · simp [deltaAmplitude]
  · intro p _ hp
    simp [deltaAmplitude, hp]
  · simp

/-- The squared-strength reading constructed directly from normalized
two-site signed root-operator norms. The bound amplitude is integer
scaled, so its squared norm in this formula is eight. -/
noncomputable def fockReading (w : Weights) (v : Occupation) (r : FullRoot) : ℝ :=
  w.atSector (sector r) *
    ((pairFockNorm boundAmplitude r : ℝ) / 8 * v.doublet +
      (pairFockNorm (deltaAmplitude neutralPartner) r : ℝ) * v.neutralPair +
      (pairFockNorm (deltaAmplitude neutralLepton) r : ℝ) * v.weakTriplet) / 2

theorem fockReading_eq (w : Weights) (v : Occupation) (r : FullRoot) :
    fockReading w v r = reading w v (sector r) := by
  rw [reading_from_reflections, fockReading, bound_fock_responses,
    diagonal_fock_response, diagonal_fock_response]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

theorem each_sector_observed (s : Sector) : ∃ r : FullRoot, sector r = s := by
  cases s <;> decide

/-- The combined trace of the actual signed three-channel model identifies
its occupations and five of its six weights under the stated calibrations.
The colour weight needs one additional normalization or separate probe. -/
theorem signed_measurements_except_colour (w w' : Weights) (v v' : Occupation)
    (hd : 0 < v.doublet) (hn : 0 < v.neutralPair) (ht : 0 ≤ v.weakTriplet)
    (rootReadings : ∀ r, fockReading w v r = fockReading w' v' r)
    (cartanReadings : threeDirections v = threeDirections v') :
    w.u = w'.u ∧ w.x = w'.x ∧ w.q = w'.q ∧ w.w = w'.w ∧ w.e = w'.e ∧ v = v' := by
  apply calibrated_measurements_except_colour w w' v v' hd hn ht _ cartanReadings
  intro s
  obtain ⟨r, rfl⟩ := each_sector_observed s
  simpa only [fockReading_eq] using rootReadings r

theorem signed_colour_invisible (w : Weights) (v : Occupation) (c : ℝ) (r : FullRoot) :
    fockReading {w with colour := c} v r = fockReading w v r := by
  simp only [fockReading_eq, colour_weight_invisible]

end MarkovScattering.ParticleD5.GaugeRates
