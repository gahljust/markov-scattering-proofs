import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An observation of exit parity gives a coordinate on the calibrated
interval for clock feedback. The hidden routes have a finite set of delays. -/

open scoped BigOperators

namespace MarkovScattering.PortClockInterval

noncomputable section

def lower (q : ℝ) : ℝ := (1 - q) / 2

def upper (q : ℝ) : ℝ := (1 + q) / 2

def calibrate (q s : ℝ) : ℝ := lower q + q * s

theorem calibration_iff {q u : ℝ} (hq : 0 < q) :
    (∃ s ∈ Set.Icc (0 : ℝ) 1, u = calibrate q s) ↔ u ∈ Set.Icc (lower q) (upper q) := by
  have hspan : upper q = lower q + q := by unfold upper lower; ring
  constructor
  · rintro ⟨s, ⟨h₀, h₁⟩, rfl⟩
    refine ⟨le_add_of_nonneg_right (mul_nonneg hq.le h₀), ?_⟩
    rw [hspan]
    exact add_le_add_left (mul_le_of_le_one_right hq.le h₁) _
  · rintro ⟨h₀, h₁⟩
    refine ⟨(u - lower q) / q, ⟨div_nonneg (sub_nonneg.mpr h₀) hq.le, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hq, one_mul]
      linarith
    · unfold calibrate
      field_simp [hq.ne']
      ring

/-- With complete-block success probability a, a failure exits in the
current parity and a success swaps the two parity states. -/
def ParityRecurrence (a e o : ℝ) : Prop := e = (1 - a) + a * o ∧ o = a * e

theorem parity_recurrence_iff {a e o : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ParityRecurrence a e o ↔ e = 1 / (1 + a) ∧ o = a / (1 + a) := by
  have hplus : 1 + a ≠ 0 := by linarith
  have hminus : 1 - a ≠ 0 := (sub_pos.mpr ha₁).ne'
  constructor
  · rintro ⟨he, ho⟩
    have hc : (1 - a) * (e * (1 + a) - 1) = 0 := by
      rw [ho] at he
      linear_combination he
    have he' : e = 1 / (1 + a) :=
      (eq_div_iff hplus).mpr (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hminus))
    exact ⟨he', by rw [ho, he', mul_div, mul_one]⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp [hplus]
      ring
    · rw [mul_div, mul_one]

def oddExit (z : ℝ) (n : ℕ) : ℝ := z ^ n / (1 + z ^ n)

def parityDefect (z : ℝ) (n : ℕ) : ℝ := (1 - z ^ n) / (1 + z ^ n)

theorem repeated_gates_parity {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1)
    {n : ℕ} (hn : 0 < n) (e o : ℝ) :
    ParityRecurrence (z ^ n) e o ↔ e = 1 / (1 + z ^ n) ∧ o = oddExit z n :=
  parity_recurrence_iff (pow_nonneg hz₀ n) (pow_lt_one₀ hz₀ hz₁ hn.ne')

structure ClockLaw (ι : Type*) [Fintype ι] where
  q : ℝ
  q_pos : 0 < q
  q_lt_one : q < 1
  weight : ι → ℝ
  weight_nonneg : ∀ j, 0 ≤ weight j
  duration : ι → ℕ
  duration_pos : ∀ j, 0 < duration j
  total : ∑ j, weight j = 1 - q

namespace ClockLaw

variable {ι : Type*} [Fintype ι] (P : ClockLaw ι)

/-- Record a fair bit on a prompt route and the exit parity on a hidden route. -/
def observed (z : ℝ) : ℝ := P.q / 2 + ∑ j, P.weight j * oddExit z (P.duration j)

def hiddenDefect (z : ℝ) : ℝ := ∑ j, P.weight j * parityDefect z (P.duration j)

def brightValue (z : ℝ) : ℝ := (P.q - P.hiddenDefect z) / (P.q + P.hiddenDefect z)

theorem observed_eq_half_sub_defect {z : ℝ} (hz : 0 ≤ z) :
    P.observed z = (1 - P.hiddenDefect z) / 2 := by
  have h (j : ι) : P.weight j * oddExit z (P.duration j) =
      (P.weight j - P.weight j * parityDefect z (P.duration j)) / 2 := by
    have hden : 1 + z ^ P.duration j ≠ 0 := by linarith [pow_nonneg hz (P.duration j)]
    unfold oddExit parityDefect
    field_simp [hden]
    ring
  unfold observed hiddenDefect
  simp_rw [h]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, P.total]
  ring

theorem hiddenDefect_nonneg {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    0 ≤ P.hiddenDefect z := by
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (P.weight_nonneg j)
  have hpow := pow_lt_one₀ hz₀ hz₁ (P.duration_pos j).ne'
  exact div_nonneg (sub_nonneg.mpr hpow.le) (by linarith [pow_nonneg hz₀ (P.duration j)])

theorem observed_interior_iff {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    P.observed z ∈ Set.Ioo (lower P.q) (upper P.q) ↔ P.hiddenDefect z < P.q := by
  rw [Set.mem_Ioo, P.observed_eq_half_sub_defect hz₀]
  unfold lower upper
  have hn := P.hiddenDefect_nonneg hz₀ hz₁
  constructor
  · intro h
    linarith [h.1]
  · intro h
    exact ⟨by linarith, by linarith [P.q_pos]⟩

/-- Apply the weighted-coordinate reflection to unit input on each external
label, with each hidden output returned after its own clock block. Here m is
the mean of the complete input, y the hidden output, and v the external output. -/
def BrightFeedback (z m v : ℝ) (y : ι → ℝ) : Prop :=
  m = P.q + (∑ j, P.weight j * z ^ P.duration j * y j) ∧
    (∀ j, y j = 2 * m - z ^ P.duration j * y j) ∧ v = 2 * m - 1

private theorem feedback_mean_iff {z : ℝ} (hz : 0 ≤ z) (m : ℝ) :
    m = P.q + (∑ j, P.weight j * z ^ P.duration j * (2 * m / (1 + z ^ P.duration j))) ↔
      m * (P.q + P.hiddenDefect z) = P.q := by
  have h (j : ι) : P.weight j * z ^ P.duration j * (2 * m / (1 + z ^ P.duration j)) =
      m * (P.weight j - P.weight j * parityDefect z (P.duration j)) := by
    have hden : 1 + z ^ P.duration j ≠ 0 := by linarith [pow_nonneg hz (P.duration j)]
    unfold parityDefect
    field_simp [hden]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, P.total, ← hiddenDefect]
  constructor <;> intro hc <;> linear_combination hc

/-- Eliminating all hidden clocks from the reflection makes the observed
odds the actual bright-mode multiplier. This also fixes the mean and every
hidden output uniquely. -/
theorem bright_feedback_iff {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1)
    (m v : ℝ) (y : ι → ℝ) :
    P.BrightFeedback z m v y ↔
      m = P.q / (P.q + P.hiddenDefect z) ∧
      (∀ j, y j = 2 * m / (1 + z ^ P.duration j)) ∧
      v = P.brightValue z := by
  have hden : 0 < P.q + P.hiddenDefect z := add_pos_of_pos_of_nonneg P.q_pos
    (P.hiddenDefect_nonneg hz₀ hz₁)
  have hv : P.brightValue z = 2 * (P.q / (P.q + P.hiddenDefect z)) - 1 := by
    unfold brightValue
    field_simp [hden.ne']
    ring
  have hhidden (j : ι) : y j = 2 * m - z ^ P.duration j * y j ↔
      y j = 2 * m / (1 + z ^ P.duration j) := by
    rw [eq_div_iff (show 1 + z ^ P.duration j ≠ 0 by linarith [pow_nonneg hz₀ (P.duration j)])]
    constructor <;> intro h <;> linear_combination h
  unfold BrightFeedback
  constructor
  · rintro ⟨hm, hy, houtput⟩
    have hy' (j : ι) := (hhidden j).mp (hy j)
    simp_rw [hy'] at hm
    have hm' := (eq_div_iff hden.ne').mpr ((P.feedback_mean_iff hz₀ m).mp hm)
    exact ⟨hm', hy', by rw [houtput, hm', hv]⟩
  · rintro ⟨hm, hy, houtput⟩
    refine ⟨?_, fun j => (hhidden j).mpr (hy j), ?_⟩
    · simp_rw [hy]
      exact (P.feedback_mean_iff hz₀ m).mpr ((eq_div_iff hden.ne').mp hm)
    · rw [houtput, hv, hm]

end ClockLaw

def odds (L U u : ℝ) : ℝ := (u - L) / (U - u)

theorem ClockLaw.observed_odds {ι : Type*} [Fintype ι] (P : ClockLaw ι)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    odds (lower P.q) (upper P.q) (P.observed z) = P.brightValue z := by
  have h : 0 < P.q + P.hiddenDefect z := add_pos_of_pos_of_nonneg P.q_pos
    (P.hiddenDefect_nonneg hz₀ hz₁)
  unfold odds ClockLaw.brightValue
  rw [P.observed_eq_half_sub_defect hz₀]
  have hn : (1 - P.hiddenDefect z) / 2 - lower P.q = (P.q - P.hiddenDefect z) / 2 := by
    unfold lower
    ring
  have hd : upper P.q - (1 - P.hiddenDefect z) / 2 = (P.q + P.hiddenDefect z) / 2 := by
    unfold upper
    ring
  rw [hn, hd]
  field_simp [h.ne']

theorem ClockLaw.feedback_output_eq_observed_odds {ι : Type*} [Fintype ι] (P : ClockLaw ι)
    {z m v : ℝ} {y : ι → ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) (hf : P.BrightFeedback z m v y) :
    v = odds (lower P.q) (upper P.q) (P.observed z) :=
  ((P.bright_feedback_iff hz₀ hz₁ m v y).mp hf).2.2.trans (P.observed_odds hz₀ hz₁).symm

/-- The derivative of the logarithm of interval odds gives the coefficient
of the canonical one-form in the calibrated coordinate. -/
theorem hasDerivAt_log_odds {L U u : ℝ} (hL : L < u) (hU : u < U) :
    HasDerivAt (fun v => Real.log (odds L U v)) ((U - L) / ((u - L) * (U - u))) u := by
  have hn := (sub_pos.mpr hL).ne'
  have hd := (sub_pos.mpr hU).ne'
  have h := (((hasDerivAt_id u).sub_const L).fun_div ((hasDerivAt_id u).const_sub U) hd).log
    (div_ne_zero hn hd)
  convert h using 1
  change (U - L) / ((u - L) * (U - u)) =
    (1 * (U - u) - (u - L) * (-1)) / (U - u) ^ 2 / ((u - L) / (U - u))
  field_simp [hn, hd]
  ring

end
end MarkovScattering.PortClockInterval
