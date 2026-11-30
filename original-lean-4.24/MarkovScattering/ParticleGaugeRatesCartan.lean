import MarkovScattering.ParticleGaugeRatesAlias
import Mathlib.Algebra.BigOperators.Fin

namespace MarkovScattering.ParticleD5.GaugeRates

open scoped BigOperators

theorem doublet_unbroken_roots : ∀ r : FullRoot,
    vectorRate r = 0 ↔ r.1.1.1 ≠ 3 ∧ r.1.1.2 ≠ 3 := by decide

theorem doublet_neutral_unbroken_roots : ∀ r : FullRoot,
    vectorRate r = 0 ∧ diagonalRate r neutralPartner = 0 ↔
      r.2 = false ∧ r.1.1.1 ≠ 3 ∧ r.1.1.2 ≠ 3 := by decide

theorem weak_triplet_cannot_break_these_roots : ∀ r : FullRoot,
    vectorRate r = 0 → diagonalRate r neutralPartner = 0 →
      diagonalRate r neutralLepton = 0 := by decide

/-- Each positive root stands for the two signed roots it represents.
The doublet leaves 24 roots. Adding the neutral pair leaves 12 roots. -/
theorem unbroken_signed_root_counts :
    2 * (Finset.univ.filter fun r : FullRoot => vectorRate r = 0).card = 24 ∧
    2 * (Finset.univ.filter fun r : FullRoot =>
      vectorRate r = 0 ∧ diagonalRate r neutralPartner = 0).card = 12 := by decide

/-- The three known channel weights, evaluated on a Cartan direction.
The first coordinate is its fourth port, and the second is its port sum. -/
def cartanReading (v : Occupation) (a b : ℝ) : ℝ :=
  v.doublet * a^2 + v.neutralPair * b^2 + v.weakTriplet * (2*a-b)^2

def directionReading (v : Occupation) (h : Fin 5 → ℝ) : ℝ :=
  cartanReading v (h 3) (∑ j, h j)

theorem cartanReading_nonnegative (v : Occupation)
    (hd : 0 ≤ v.doublet) (hn : 0 ≤ v.neutralPair) (ht : 0 ≤ v.weakTriplet) (a b : ℝ) :
    0 ≤ cartanReading v a b := by
  unfold cartanReading
  positivity

/-- Once the doublet and the neutral pair are occupied, the invisible
Cartan directions are exactly the linear orthogonal complement of their
two weight vectors. The triplet does not reduce it further. -/
theorem unbroken_cartan (v : Occupation)
    (hd : 0 < v.doublet) (hn : 0 < v.neutralPair) (ht : 0 ≤ v.weakTriplet) (h : Fin 5 → ℝ) :
    directionReading v h = 0 ↔ h 3 = 0 ∧ (∑ j, h j) = 0 := by
  unfold directionReading cartanReading
  constructor
  · intro zero
    have hp := mul_nonneg ht (sq_nonneg (2 * h 3 - ∑ j, h j))
    have hd0 := mul_nonneg hd.le (sq_nonneg (h 3))
    have hn0 := mul_nonneg hn.le (sq_nonneg (∑ j, h j))
    have h1 : v.doublet * (h 3)^2 = 0 := by linarith
    have h2 : v.neutralPair * (∑ j, h j)^2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hd.ne'),
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hn.ne')⟩
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    ring

def threeDirections (v : Occupation) : ℝ × ℝ × ℝ :=
  (cartanReading v 0 1, cartanReading v 1 1, cartanReading v 1 0)

/-- Three absolutely calibrated independent Cartan measurements recover
all occupations, without calibration of the charged-root weights. -/
theorem cartan_readings_identify_occupations (v v' : Occupation)
    (h : threeDirections v = threeDirections v') : v = v' := by
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg (fun t => t.2.1) h
  have h₂ := congrArg (fun t => t.2.2) h
  cases v
  cases v'
  simp [threeDirections, cartanReading] at h₀ h₁ h₂
  congr 1 <;> linarith

/-- A calibrated neutral Cartan observable separates the root-only alias. -/
theorem cartan_separates_root_alias :
    cartanReading unitOccupations 0 1 = 2 ∧
      cartanReading alternativeOccupations 0 1 = 4 := by
  norm_num [cartanReading, unitOccupations, alternativeOccupations]

private theorem weight_recovered_at_active_sector (w w' : Weights) (v : Occupation) (s : Sector)
    (active : v.response s ≠ 0) (same : reading w v s = reading w' v s) :
    w.atSector s = w'.atSector s := by
  unfold reading at same
  have h : (w.atSector s - w'.atSector s) * v.response s = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right active)

/-- All non-colour reflection weights are determined by the charged and
calibrated Cartan observations on the occupied model. -/
theorem calibrated_measurements_except_colour (w w' : Weights) (v v' : Occupation)
    (hd : 0 < v.doublet) (hn : 0 < v.neutralPair) (ht : 0 ≤ v.weakTriplet)
    (rootReadings : ∀ s, reading w v s = reading w' v' s)
    (cartanReadings : threeDirections v = threeDirections v') :
    w.u = w'.u ∧ w.x = w'.x ∧ w.q = w'.q ∧ w.w = w'.w ∧ w.e = w'.e ∧ v = v' := by
  have sameV := cartan_readings_identify_occupations v v' cartanReadings
  subst v'
  have h (s : Sector) (active : 0 < v.response s) :=
    weight_recovered_at_active_sector w w' v s active.ne' (rootReadings s)
  have hu : w.u = w'.u := h .u (by
    norm_num [Occupation.response, responses]
    linarith)
  have hx : w.x = w'.x := h .xNear (by
    norm_num [Occupation.response, responses]
    linarith)
  have hq : w.q = w'.q := h .qNear (by
    norm_num [Occupation.response, responses]
    linarith)
  have hw : w.w = w'.w := h .w (by
    norm_num [Occupation.response, responses]
    linarith)
  have he : w.e = w'.e := h .e (by
    norm_num [Occupation.response, responses]
    linarith)
  exact ⟨hu, hx, hq, hw, he, rfl⟩

/-- The root and Cartan measurements leave the colour weight free.
The occupation is unchanged and every other weight is held fixed. -/
theorem colour_weight_invisible (w : Weights) (v : Occupation) (c : ℝ) (s : Sector) :
    reading {w with colour := c} v s = reading w v s := by
  cases s <;> simp [reading, Weights.atSector, Occupation.response, responses]

/-- The charged rates plus three independently calibrated Cartan readings
identify the occupations and all positive sector weights once the total
reflection rate is fixed. Both the doublet and the neutral pair must be
occupied. This identifies the specified model's inputs rather than a
physical mass mechanism. -/
theorem calibrated_measurements_identify_model (w w' : Weights) (v v' : Occupation)
    (hd : 0 < v.doublet) (hn : 0 < v.neutralPair) (ht : 0 ≤ v.weakTriplet)
    (rootReadings : ∀ s, reading w v s = reading w' v' s)
    (cartanReadings : threeDirections v = threeDirections v')
    (total : (∑ r : FullRoot, w.atSector (sector r)) = ∑ r : FullRoot, w'.atSector (sector r)) :
    w = w' ∧ v = v' := by
  obtain ⟨hu, hx, hq, hw, he, sameV⟩ :=
    calibrated_measurements_except_colour w w' v v' hd hn ht rootReadings cartanReadings
  subst v'
  have bySector (s : Sector) : w.atSector s - w'.atSector s =
      if s = .gluon then w.colour - w'.colour else 0 := by
    cases s <;> simp [Weights.atSector, hu, hx, hq, hw, he]
  have hsum : (∑ r : FullRoot, (w.atSector (sector r) - w'.atSector (sector r))) =
      3 * (w.colour - w'.colour) := by
    simp only [bySector]
    rw [← Finset.sum_filter, Finset.sum_const, positive_root_counts]
    norm_num [pairCount, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, total, sub_self] at hsum
  have hc : w.colour = w'.colour := by linarith
  constructor
  · cases w
    cases w'
    congr
  · rfl

end MarkovScattering.ParticleD5.GaugeRates
