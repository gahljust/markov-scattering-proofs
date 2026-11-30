import MarkovScattering.PortReadoutBridge
import Mathlib.LinearAlgebra.Matrix.Notation

/-! For the two visible labels, the signed translation after the weighted
reflection returns in four steps exactly when the same weights give perfect
resonant conversion. -/

open scoped BigOperators

namespace MarkovScattering.PortParityMode

noncomputable section

abbrev PortMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- The weighted function-coordinate reflection for two labels of masses
x and 1−x. -/
def compression (x : ℝ) : PortMatrix :=
  !![2 * x - 1, 2 * (1 - x); 2 * x, 1 - 2 * x]

def signedTranslation : PortMatrix := !![-1, 0; 0, 1]

def turn (x : ℝ) : PortMatrix := signedTranslation * compression x

theorem turn_eq (x : ℝ) : turn x = !![1 - 2 * x, -2 * (1 - x); 2 * x, 1 - 2 * x] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, signedTranslation, compression, Matrix.mul_apply, Fin.sum_univ_two]

theorem turn_characteristic (x : ℝ) :
    turn x * turn x - (2 * (1 - 2 * x)) • turn x + 1 = 0 := by
  rw [turn_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem turn_sq_first_entry (x : ℝ) :
    (turn x * turn x) 0 0 = 2 * (1 - 2 * x) ^ 2 - 1 := by
  simp [turn_eq, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem turn_sq_eq_neg_one_iff (x : ℝ) :
    turn x * turn x = -1 ↔ x = 1 / 2 := by
  constructor
  · intro h
    have hc := congrArg (fun M : PortMatrix => M 0 0) h
    change (turn x * turn x) 0 0 = (-(1 : PortMatrix)) 0 0 at hc
    rw [turn_sq_first_entry] at hc
    change 2 * (1 - 2 * x) ^ 2 - 1 = -1 at hc
    have hs : (1 - 2 * x) ^ 2 = 0 := by linarith only [hc]
    linarith only [pow_eq_zero hs]
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [turn_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem turn_four_of_half (x : ℝ) (h : turn x * turn x = -1) : turn x ^ 4 = 1 := by
  have hsq : turn x ^ 2 = -1 := by simpa only [pow_two] using h
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  simp

private theorem turn_four_first_entry (x : ℝ) :
    (turn x ^ 4) 0 0 = 1 - 32 * x * (1 - x) * (1 - 2 * x) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  simp [pow_two, turn_eq, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem turn_four_eq_one_iff {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    turn x ^ 4 = 1 ↔ x = 1 / 2 := by
  constructor
  · intro h
    have hc := congrArg (fun M : PortMatrix => M 0 0) h
    change (turn x ^ 4) 0 0 = (1 : PortMatrix) 0 0 at hc
    rw [turn_four_first_entry] at hc
    change 1 - 32 * x * (1 - x) * (1 - 2 * x) ^ 2 = 1 at hc
    have hm : 32 * x * (1 - x) * (1 - 2 * x) ^ 2 = 0 := by linarith only [hc]
    have hn : 32 * x * (1 - x) ≠ 0 := (mul_pos (mul_pos (by norm_num) hx₀) (sub_pos.mpr hx₁)).ne'
    linarith only [pow_eq_zero ((mul_eq_zero.mp hm).resolve_left hn)]
  · intro h
    exact turn_four_of_half x ((turn_sq_eq_neg_one_iff x).mpr h)

/-- The first positive return of the signed translation is at step four. -/
def ExactPeriodFour (x : ℝ) : Prop :=
  turn x ^ 4 = 1 ∧ ∀ k : ℕ, 0 < k → k < 4 → turn x ^ k ≠ 1

theorem exactPeriodFour_iff {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    ExactPeriodFour x ↔ x = 1 / 2 := by
  constructor
  · intro h
    exact (turn_four_eq_one_iff hx₀ hx₁).mp h.1
  · intro h
    have hsq := (turn_sq_eq_neg_one_iff x).mpr h
    have h₄ := turn_four_of_half x hsq
    have hsign : -(1 : PortMatrix) ≠ 1 := by
      intro he
      have hc := congrArg (fun M : PortMatrix => M 0 0) he
      norm_num at hc
    have h₁ : turn x ≠ 1 := by
      intro he
      apply hsign
      simpa [he] using hsq.symm
    refine ⟨h₄, fun k hk₀ hk₄ => ?_⟩
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · simpa only [pow_one] using h₁
    · rw [pow_two, hsq]
      exact hsign
    · intro he
      have hh : turn x ^ 4 = turn x := by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, he, one_mul]
      exact h₁ (hh.symm.trans h₄)

open EmitterPortResponse

variable (P : Weights)

def eventProbability : ℝ := P.p0 / (P.p0 + P.p1)

theorem eventProbability_pos : 0 < eventProbability P :=
  div_pos P.p0_pos (add_pos P.p0_pos P.p1_pos)

theorem eventProbability_lt_one : eventProbability P < 1 := by
  unfold eventProbability
  rw [div_lt_one (add_pos P.p0_pos P.p1_pos)]
  linarith [P.p1_pos]

theorem perfect_conversion_iff_half :
    P.conversionProbability 1 = 1 ↔ eventProbability P = 1 / 2 := by
  rw [P.perfect_conversion_iff_labelImbalance_zero]
  change 1 - 2 * P.p0 / (P.p0 + P.p1) = 0 ↔ eventProbability P = 1 / 2
  rw [mul_div_assoc]
  change 1 - 2 * eventProbability P = 0 ↔ eventProbability P = 1 / 2
  constructor <;> intro h <;> linarith only [h]

theorem perfect_conversion_iff_turn_sq_eq_neg_one :
    P.conversionProbability 1 = 1 ↔ turn (eventProbability P) * turn (eventProbability P) = -1 :=
  (perfect_conversion_iff_half P).trans (turn_sq_eq_neg_one_iff (eventProbability P)).symm

theorem perfect_conversion_iff_exact_period_four :
    P.conversionProbability 1 = 1 ↔ ExactPeriodFour (eventProbability P) :=
  (perfect_conversion_iff_half P).trans
    (exactPeriodFour_iff (eventProbability_pos P) (eventProbability_lt_one P)).symm

end
end MarkovScattering.PortParityMode
