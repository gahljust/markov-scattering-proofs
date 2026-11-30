import MarkovScattering.ParticleNeutralInventory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
The low-weight Cartan spectra selected by the fourth/sixth coroot test.
Each monomial trace sums over actual weight occurrences in the four
summand types. The interference calibration supplies these traces.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleNeutralInventory

variable {J W C S : Type*} [Fintype J] [Fintype W] [Fintype C] [Fintype S]

abbrev Weight (J W C S : Type*) :=
  (J × (Fin 2 × Fin 3)) ⊕ (W × Fin 2) ⊕ (C × Fin 3) ⊕ S

structure Axes where
  weak : ℝ
  colour : ℝ
  orientedColour : ℝ
  central : ℝ

def weakWeight (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def colourWeight (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

def orientedWeight (i : Fin 3) : ℝ := if i = 2 then -2 else 1

noncomputable def Inventory.axes (v : Inventory J W C S) : Weight J W C S → Axes
  | .inl (j, u, c) =>
    ⟨weakWeight u, orientation (v.jointOrientation j) * colourWeight c,
      orientation (v.jointOrientation j) * orientedWeight c, v.jointCharge j⟩
  | .inr (.inl (w, u)) => ⟨weakWeight u, 0, 0, v.weakCharge w⟩
  | .inr (.inr (.inl (c, u))) =>
    ⟨0, orientation (v.colourOrientation c) * colourWeight u,
      orientation (v.colourOrientation c) * orientedWeight u, v.colourCharge c⟩
  | .inr (.inr (.inr s)) => ⟨0, 0, 0, v.singletCharge s⟩

/-- The calibrated trace of (W^a C^b T^c q^d) on the explicit weight
occurrences. -/
noncomputable def Inventory.trace (v : Inventory J W C S) (a b c d : ℕ) : ℝ :=
  ∑ x : Weight J W C S,
    let p := v.axes x
    p.weak ^ a * p.colour ^ b * p.orientedColour ^ c * p.central ^ d

def weakFactor (a : ℕ) : ℝ := ∑ i, weakWeight i ^ a

def colourFactor (b c : ℕ) : ℝ := ∑ i, colourWeight i ^ b * orientedWeight i ^ c

variable {I : Type*} [Fintype I]

def orientedMoment (sign : I → Bool) (q : I → ℝ) (n d : ℕ) : ℝ :=
  ∑ i, orientation (sign i) ^ n * q i ^ d

private theorem joint_sum (a b c : ℕ) (χ : Bool) (v : ℝ) :
    (∑ u : Fin 2, ∑ k : Fin 3,
      weakWeight u ^ a * (orientation χ * colourWeight k) ^ b *
        (orientation χ * orientedWeight k) ^ c * v) =
    weakFactor a * colourFactor b c * (orientation χ ^ (b + c) * v) := by
  simp only [weakFactor, colourFactor, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, mul_pow, mul_pow]
  ring

private theorem weak_sum (a b c : ℕ) (v : ℝ) :
    (∑ i : Fin 2, weakWeight i ^ a * (0 : ℝ) ^ b * (0 : ℝ) ^ c * v) =
      weakFactor a * (0 : ℝ) ^ b * (0 : ℝ) ^ c * v := by
  simp only [weakFactor, Finset.sum_mul]

private theorem colour_sum (a b c : ℕ) (χ : Bool) (v : ℝ) :
    (∑ i : Fin 3, (0 : ℝ) ^ a * (orientation χ * colourWeight i) ^ b *
      (orientation χ * orientedWeight i) ^ c * v) =
      (0 : ℝ) ^ a * colourFactor b c * (orientation χ ^ (b + c) * v) := by
  simp only [colourFactor, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add, mul_pow, mul_pow]
  ring

/-- The traces factor into the weak and colour spectra and the measured central
charges. This identity works at any monomial degree. -/
theorem trace_eq_factors (v : Inventory J W C S) (a b c d : ℕ) :
    v.trace a b c d =
      weakFactor a * colourFactor b c * orientedMoment v.jointOrientation v.jointCharge (b + c) d +
      (weakFactor a * (0 : ℝ) ^ b * (0 : ℝ) ^ c * moment v.weakCharge d +
      ((0 : ℝ) ^ a * colourFactor b c * orientedMoment v.colourOrientation v.colourCharge (b + c) d +
      (0 : ℝ) ^ a * (0 : ℝ) ^ b * (0 : ℝ) ^ c * moment v.singletCharge d)) := by
  simp only [Inventory.trace, Inventory.axes, Fintype.sum_sum_type, Fintype.sum_prod_type,
    joint_sum, weak_sum, colour_sum, orientedMoment, moment, ← Finset.mul_sum]


private theorem moment_zero (q : I → ℝ) : moment q 0 = Fintype.card I := by
  simp [moment]

private theorem orientedMoment_even (sign : I → Bool) (q : I → ℝ) {n : ℕ}
    (hn : Even n) (d : ℕ) : orientedMoment sign q n d = moment q d := by
  obtain ⟨m, rfl⟩ := hn
  apply Finset.sum_congr rfl
  intro i _
  have hs : orientation (sign i) ^ 2 = 1 := by cases sign i <;> norm_num [orientation]
  rw [← two_mul, pow_mul, hs, one_pow, one_mul]

private theorem orientedMoment_odd_zero (sign : I → Bool) (q : I → ℝ) {n : ℕ}
    (hn : Odd n) : orientedMoment sign q n 0 = orientationSum sign := by
  obtain ⟨m, rfl⟩ := hn
  apply Finset.sum_congr rfl
  intro i _
  have hs : orientation (sign i) ^ 2 = 1 := by cases sign i <;> norm_num [orientation]
  rw [pow_add, pow_mul, hs, one_pow, one_mul, pow_one, pow_zero, mul_one]

/-- Absolute calibrated readings as monomial traces on the Cartan axes.
The preclassification equalities on the pure coroots are used before
this interface and become identities on the selected carrier. -/
structure CartanReadings (v : Inventory J W C S) (k : ℕ) : Prop where
  weakFourth : v.trace 4 0 0 0 = 8 * k
  colourFourth : v.trace 0 4 0 0 = 8 * k
  mixedFourth : v.trace 2 2 0 0 = 4 * k
  weakSquareChargeSquare : v.trace 2 0 0 2 = 24 * k
  colourSquareChargeSquare : v.trace 0 2 0 2 = 44 * k
  chargeFourth : v.trace 0 0 0 4 = 2280 * k
  mixedFourthCharge : v.trace 2 2 0 1 = 4 * k
  weakSquareOrientedCube : v.trace 2 0 3 0 = -12 * k
  weakFourthCharge : v.trace 4 0 0 1 = 0
  colourFourthCharge : v.trace 0 4 0 1 = 0
  colourSquareChargeCube : v.trace 0 2 0 3 = -108 * k
  orientedFifth : v.trace 0 0 5 0 = 0
  chargeFifth : v.trace 0 0 0 5 = 4320 * k
  mixedFourthChargeSquare : v.trace 2 2 0 2 = 4 * k
  colourSquareChargeFourth : v.trace 0 2 0 4 = 548 * k
  chargeSixth : v.trace 0 0 0 6 = 60600 * k

theorem cartanReadings_to_readings (v : Inventory J W C S) (k : ℕ) (h : CartanReadings v k) :
    Readings v k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  have e20 : (2 : Fin 3) ≠ 0 := by decide
  have e21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [e20, e21, Ne.symm e20, Ne.symm e21, trace_eq_factors, weakFactor, colourFactor, weakWeight, colourWeight, orientedWeight,
    Fin.sum_univ_two, Fin.sum_univ_three, moment_zero,
    orientedMoment_even _ _ (by decide : Even 0), orientedMoment_even _ _ (by decide : Even 2),
    orientedMoment_even _ _ (by decide : Even 4), orientedMoment_odd_zero _ _ (by decide : Odd 3),
    orientedMoment_odd_zero _ _ (by decide : Odd 5)] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have h3' : (Fintype.card J : ℝ) = (k : ℝ) := by exact_mod_cast h3
  constructor <;> (try unfold Inventory.centralMoment) <;> linarith

/-- The degree-four through degree-six calibrated Cartan readings identify
the charged inventory on the carrier admitted by the coroot exclusion. -/
theorem recover_from_cartan_traces (v : Inventory J W C S) (k : ℕ) (h : CartanReadings v k) :
    Recovered v k :=
  recover_inventory v k (cartanReadings_to_readings v k h)

end MarkovScattering.ParticleNeutralInventory
