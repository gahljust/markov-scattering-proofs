import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite probability measures on an interval: moment bounds and three-atom realization. -/
namespace ReturnMomentRegion

open scoped BigOperators

theorem moment_bounds {n : ℕ} (a b : ℝ) (w c : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, a ≤ c i ∧ c i ≤ b)
    (hs : ∑ i, w i = 1) :
    let x := ∑ i, w i * c i
    let y := ∑ i, w i * (c i)^2
    a ≤ x ∧ x ≤ b ∧ x^2 ≤ y ∧ y ≤ (a+b)*x-a*b := by
  dsimp
  have hlo : 0 ≤ ∑ i, w i * (c i - a) := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hc i).1)
  have hhi : 0 ≤ ∑ i, w i * (b - c i) := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hc i).2)
  have hvar : 0 ≤ ∑ i, w i * (c i - ∑ j, w j * c j)^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hchord : 0 ≤ ∑ i, w i * ((c i - a) * (b - c i)) := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr (hc i).1) (sub_nonneg.mpr (hc i).2))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hlo hhi
  simp only [show ∀ i : Fin n, w i * (c i - ∑ j, w j * c j) ^ 2 = w i * (c i)^2 - 2 * (w i * c i) * (∑ j, w j * c j) + w i * (∑ j, w j * c j)^2 by intro i; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hvar
  simp only [show ∀ i : Fin n, w i * ((c i - a) * (b - c i)) = (b+a)*(w i*c i) - w i*(c i)^2 - w i*(a*b) by intro i; ring, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hchord
  rw [hs] at hlo hhi hvar hchord
  constructor <;> [skip; constructor <;> [skip; constructor]] <;> nlinarith

/-- Three atoms at the left endpoint, mean, and right endpoint realize each point. -/
theorem three_atom_realization (a b x y : ℝ) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) (hlo : x^2 ≤ y)
    (hhi : y ≤ (a+b)*x-a*b) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      p+q+r=1 ∧ p*a+q*x+r*b=x ∧ p*a^2+q*x^2+r*b^2=y := by
  by_cases hx : x = a ∨ x = b
  · rcases hx with rfl | rfl
    · have : y = x^2 := by nlinarith
      subst y
      exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by ring, by ring, by ring⟩
    · have : y = x^2 := by nlinarith
      subst y
      exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by ring, by ring, by ring⟩
  · have hxa : a < x := lt_of_le_of_ne hax (Ne.symm (fun h => hx (Or.inl h)))
    have hxxb : x < b := lt_of_le_of_ne hxb (fun h => hx (Or.inr h))
    have hd : 0 < (x-a)*(b-x) := mul_pos (sub_pos.mpr hxa) (sub_pos.mpr hxxb)
    have he : 0 < b-a := sub_pos.mpr hab
    let t := (y-x^2)/((x-a)*(b-x))
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hd)
    have ht1 : t ≤ 1 := by
      dsimp [t]
      apply (div_le_one hd).2
      nlinarith
    refine ⟨t*(b-x)/(b-a), 1-t, t*(x-a)/(b-a), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr hxb)) (le_of_lt he)
    · linarith
    · exact div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr hax)) (le_of_lt he)
    · field_simp; ring
    · field_simp; ring
    · dsimp [t]
      field_simp [ne_of_gt hd, ne_of_gt he, ne_of_gt (sub_pos.mpr hxa), ne_of_gt (sub_pos.mpr hxxb)]
      <;> ring

end ReturnMomentRegion
