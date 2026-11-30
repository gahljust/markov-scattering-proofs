import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

/-!
# The weak charge and the ratio of one-loop coefficients

This file proves real algebra about two statements of the notes.

* The weak charge `1 - 4 sin2`, with `sin2 = g'^2 / (g^2 + g'^2)`, equals
  `(g^2 - 3 g'^2) / (g^2 + g'^2)`; it is `-1/2` at `sin2 = 3/8`; it is positive
  exactly when `sin2 < 1/4`.
* For three inverse couplings `x_i = x_U + b_i * tau` with a common start, the ratio
  `(x_3 - x_2) / (x_2 - x_1)` equals `B = (b_3 - b_2) / (b_2 - b_1)`, which depends
  neither on the start nor on `tau`, and is unchanged when the same number is added to
  all three coefficients. The values `B = 115/218` and `B = 1/2` are checked for the
  coefficient triples quoted in the notes. If the measured ratio differs from `B`, no
  common start and `tau` reproduce the three values.

The coefficient triples are quoted from the notes, not derived here.
-/

namespace MarkovScattering.WeakCharge

/-- The weak mixing quantity `sin2 = g'^2 / (g^2 + g'^2)`. -/
noncomputable def sin2 (g g' : ℝ) : ℝ := g' ^ 2 / (g ^ 2 + g' ^ 2)

/-- The ratio `B = (b₃ - b₂) / (b₂ - b₁)` of one-loop coefficient differences. -/
noncomputable def ratioB (b₁ b₂ b₃ : ℝ) : ℝ := (b₃ - b₂) / (b₂ - b₁)

/-- Inverse coupling ratio `(x₃ - x₂) / (x₂ - x₁)`. -/
noncomputable def ratioX (x₁ x₂ x₃ : ℝ) : ℝ := (x₃ - x₂) / (x₂ - x₁)

/-- THEOREM-6 (xv.o): `1 - 4 sin2 = (g^2 - 3 g'^2) / (g^2 + g'^2)`. -/
theorem weakCharge_eq (g g' : ℝ) (h : g ^ 2 + g' ^ 2 ≠ 0) :
    1 - 4 * sin2 g g' = (g ^ 2 - 3 * g' ^ 2) / (g ^ 2 + g' ^ 2) := by
  unfold sin2
  field_simp
  ring

/-- The weak charge is `-1/2` at `sin2 = 3/8`. -/
theorem weakCharge_at_three_eighths {s : ℝ} (h : s = 3 / 8) : 1 - 4 * s = -1 / 2 := by
  subst h; norm_num

/-- The weak charge is positive exactly when `sin2 < 1/4`. -/
theorem weakCharge_pos_iff (s : ℝ) : 0 < 1 - 4 * s ↔ s < 1 / 4 := by
  constructor <;> intro h <;> linarith

/-- THEOREM-6 (xviii): with a common start, `(x₃ - x₂)/(x₂ - x₁) = B`. -/
theorem ratioX_eq_ratioB (xU τ b₁ b₂ b₃ : ℝ) (hτ : τ ≠ 0) (hb : b₂ ≠ b₁) :
    ratioX (xU + b₁ * τ) (xU + b₂ * τ) (xU + b₃ * τ) = ratioB b₁ b₂ b₃ := by
  unfold ratioX ratioB
  have h : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb
  have e1 : xU + b₃ * τ - (xU + b₂ * τ) = (b₃ - b₂) * τ := by ring
  have e2 : xU + b₂ * τ - (xU + b₁ * τ) = (b₂ - b₁) * τ := by ring
  rw [e1, e2, mul_div_mul_right _ _ hτ]

/-- Adding the same number to all three coefficients leaves `B` unchanged. -/
theorem ratioB_add (c b₁ b₂ b₃ : ℝ) :
    ratioB (b₁ + c) (b₂ + c) (b₃ + c) = ratioB b₁ b₂ b₃ := by
  unfold ratioB
  have e1 : b₃ + c - (b₂ + c) = b₃ - b₂ := by ring
  have e2 : b₂ + c - (b₁ + c) = b₂ - b₁ := by ring
  rw [e1, e2]

/-- The Standard-Model coefficients `(41/10, -19/6, -7)` give `B = 115/218`. -/
theorem ratioB_standardModel : ratioB (41 / 10) (-19 / 6) (-7) = 115 / 218 := by
  unfold ratioB; norm_num

/-- Coefficients `(c, c - 22/3, c - 11)` of complete multiplets give `B = 1/2`. -/
theorem ratioB_complete (c : ℝ) : ratioB c (c - 22 / 3) (c - 11) = 1 / 2 := by
  unfold ratioB
  have e1 : c - 11 - (c - 22 / 3) = -11 / 3 := by ring
  have e2 : c - 22 / 3 - c = -22 / 3 := by ring
  rw [e1, e2]; norm_num

/-- If the measured ratio differs from `B`, no common start and `τ` reach all three values. -/
theorem no_common_start (x₁ x₂ x₃ b₁ b₂ b₃ : ℝ) (hb : b₂ ≠ b₁) (hx : x₂ ≠ x₁)
    (hne : ratioX x₁ x₂ x₃ ≠ ratioB b₁ b₂ b₃) :
    ¬ ∃ xU τ : ℝ, x₁ = xU + b₁ * τ ∧ x₂ = xU + b₂ * τ ∧ x₃ = xU + b₃ * τ := by
  rintro ⟨xU, τ, h1, h2, h3⟩
  apply hne
  have hτ : τ ≠ 0 := by
    rintro rfl
    apply hx
    rw [h1, h2]; ring
  rw [h1, h2, h3]
  exact ratioX_eq_ratioB xU τ b₁ b₂ b₃ hτ hb

end MarkovScattering.WeakCharge
