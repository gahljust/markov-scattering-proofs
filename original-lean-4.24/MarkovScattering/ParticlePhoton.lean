import MarkovScattering.ParticleD5
import Mathlib.Data.Nat.Choose.Basic

/-!
The real electric-charge observer on the (D_5) spinor keeps the three
colour transpositions. The fourth Levi reflection, the weak transposition,
is omitted. These are classes of the resulting restricted chain.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5

/-- The electric charge in units of (1/6), obtained from
(Q=(x_0+x_1+x_2)/3-x_4) in the unscaled coordinates. -/
def sixElectricCharge (x : Spinor) : ℤ :=
  twiceWeight x.1 0 + twiceWeight x.1 1 + twiceWeight x.1 2 - 3 * twiceWeight x.1 4

def photonCounts (x : Spinor) : ℕ × Bool × Bool := (colour x.1, x.1 3, x.1 4)

private theorem photonCounts_reflect : ∀ (i : Fin 4) (x : Spinor), i ≠ 3 →
    photonCounts (reflect i x) = photonCounts x := by
  decide

theorem photonCounts_iff_matter_and_charge : ∀ x y : Spinor,
    photonCounts x = photonCounts y ↔ label x = label y ∧ sixElectricCharge x = sixElectricCharge y := by
  decide

theorem colour_reflections_preserve_electric_charge (i : Fin 4) (hi : i ≠ 3) (x : Spinor) :
    sixElectricCharge (reflect i x) = sixElectricCharge x :=
  ((photonCounts_iff_matter_and_charge _ _).1 (photonCounts_reflect i x hi)).2

def photonRate (rate : Fin 4 → ℝ) (i : Fin 4) : ℝ := if i = 3 then 0 else rate i

noncomputable def photonWalk (rate : Fin 4 → ℝ) (pos : ∀ i, i ≠ 3 → 0 < rate i) :
    ParticleWalk.Walk Spinor (Fin 4) := by
  have nonneg (i : Fin 4) : 0 ≤ photonRate rate i := by
    unfold photonRate
    split
    · exact le_refl 0
    · exact (pos _ (by assumption)).le
  have total_pos : 0 < ∑ i, photonRate rate i :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => nonneg i)).2
      ⟨0, Finset.mem_univ _, by simpa [photonRate] using pos 0 (by decide)⟩
  exact weightedWalk (photonRate rate) nonneg total_pos

private theorem photonCounts_complete : ∀ x y : Spinor, photonCounts x = photonCounts y →
    ∃ i : Fin 4, changeColour i x = y := by
  decide

theorem photon_communicates_iff_counts (rate : Fin 4 → ℝ) (pos : ∀ i, i ≠ 3 → 0 < rate i)
    (x y : Spinor) : (photonWalk rate pos).Communicates x y ↔ photonCounts x = photonCounts y := by
  let W := photonWalk rate pos
  rw [W.communicates_iff_reaches]
  constructor
  · apply W.reaches_preserves
    intro i hi z
    have h : i ≠ 3 := by
      intro he
      change 0 < photonRate rate i at hi
      simp [photonRate, he] at hi
    exact photonCounts_reflect i z h
  · intro h
    obtain ⟨i, rfl⟩ := photonCounts_complete x y h
    unfold changeColour
    split
    next => exact W.reaches_self x
    next hi =>
      exact W.reaches_append (W.reaches_self x) ((W.kernel_pos_iff _ _).2
        ⟨i, by change 0 < photonRate rate i; simpa [photonRate, hi] using pos i hi, rfl⟩)

theorem photon_communicates_iff_matter_and_charge
    (rate : Fin 4 → ℝ) (pos : ∀ i, i ≠ 3 → 0 < rate i) (x y : Spinor) :
    (photonWalk rate pos).Communicates x y ↔ label x = label y ∧ sixElectricCharge x = sixElectricCharge y :=
  (photon_communicates_iff_counts rate pos x y).trans (photonCounts_iff_matter_and_charge x y)

theorem photon_class_keys :
    (Finset.univ.image photonCounts : Finset (ℕ × Bool × Bool)) =
      {(0, false, false), (0, true, true), (1, false, true), (1, true, false),
        (2, false, false), (2, true, true), (3, false, true), (3, true, false)} := by
  decide

theorem photon_class_sizes : ∀ x : Spinor,
    (Finset.univ.filter fun y : Spinor => photonCounts y = photonCounts x).card =
      Nat.choose 3 (colour x.1) := by
  decide

def neutralLepton : Spinor := ⟨fun i => i ≠ 3, by decide⟩

def neutralPartner : Spinor := ⟨fun _ => false, by decide⟩

theorem electric_charge_levels :
    (Finset.univ.image sixElectricCharge : Finset ℤ) = {-6, -4, -2, 0, 2, 4, 6} := by
  decide

theorem electric_charge_level_sizes : ∀ q ∈ (Finset.univ.image sixElectricCharge : Finset ℤ),
    (Finset.univ.filter fun x : Spinor => sixElectricCharge x = q).card =
      if q = 0 then 2 else if q = -6 ∨ q = 6 then 1 else 3 := by
  intro q h
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
  exact (show ∀ x : Spinor,
    (Finset.univ.filter fun y : Spinor => sixElectricCharge y = sixElectricCharge x).card =
      if sixElectricCharge x = 0 then 2
      else if sixElectricCharge x = -6 ∨ sixElectricCharge x = 6 then 1 else 3 by decide) x

theorem neutral_level :
    (Finset.univ.filter fun x : Spinor => sixElectricCharge x = 0) =
      {neutralLepton, neutralPartner} := by
  decide

/-- The real photon observer identifies a shared neutral level, which
contains two distinct restricted communication classes. -/
theorem neutral_level_has_two_restricted_classes
    (rate : Fin 4 → ℝ) (pos : ∀ i, i ≠ 3 → 0 < rate i) :
    ∃ x y : Spinor, label x = .leptonDoublet ∧ label y = .neutrinoPartner ∧
      sixElectricCharge x = 0 ∧ sixElectricCharge y = 0 ∧
      ¬ (photonWalk rate pos).Communicates x y := by
  refine ⟨neutralLepton, neutralPartner, by decide, by decide, by decide, by decide, ?_⟩
  rw [photon_communicates_iff_counts]
  decide

end MarkovScattering.ParticleD5
