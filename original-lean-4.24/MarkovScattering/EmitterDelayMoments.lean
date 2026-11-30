import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite positive delay measure: its first three odd moments satisfy an
exact variance identity. Equality means all lengths with positive weight agree. -/

namespace MarkovScattering.EmitterDelayMoments

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def moment (w l : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i, w i * l i ^ n

def pairTerm (w l : ι → ℝ) (i j : ι) : ℝ :=
  w i * w j * l i * l j * (l i ^ 2 - l j ^ 2) ^ 2

theorem moment_identity (w l : ι → ℝ) :
    moment w l 1 * moment w l 5 - (moment w l 3) ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, pairTerm w l i j := by
  classical
  unfold moment pairTerm
  rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have hsym : (∑ i, ∑ j, w i * l i ^ 5 * (w j * l j ^ 1)) =
      ∑ i, ∑ j, w i * l i ^ 1 * (w j * l j ^ 5) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hexpand : (∑ i, ∑ j, w i * w j * l i * l j * (l i ^ 2 - l j ^ 2) ^ 2) =
      (∑ i, ∑ j, w i * l i ^ 1 * (w j * l j ^ 5)) +
      (∑ i, ∑ j, w i * l i ^ 5 * (w j * l j ^ 1)) -
      2 * (∑ i, ∑ j, w i * l i ^ 3 * (w j * l j ^ 3)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexpand, hsym]
  ring

omit [Fintype ι] in
theorem pair_nonneg (w l : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i, 0 < l i) (i j : ι) : 0 ≤ pairTerm w l i j := by
  unfold pairTerm
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hw j))
    (hl i).le) (hl j).le) (sq_nonneg _)

theorem moment_nonneg (w l : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i, 0 < l i) :
    0 ≤ moment w l 1 * moment w l 5 - (moment w l 3) ^ 2 := by
  rw [moment_identity]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => pair_nonneg w l hw hl i j)

theorem moment_eq_zero_iff (w l : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i, 0 < l i) :
    moment w l 1 * moment w l 5 - (moment w l 3) ^ 2 = 0 ↔
      ∀ i j, 0 < w i → 0 < w j → l i = l j := by
  rw [moment_identity]
  have hsum : (1 / 2 : ℝ) * (∑ i, ∑ j, pairTerm w l i j) = 0 ↔
      ∀ i j, pairTerm w l i j = 0 := by
    constructor
    · intro h i j
      have h : (∑ i, ∑ j, pairTerm w l i j) = 0 :=
        (mul_eq_zero.mp h).resolve_left (by norm_num)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun n _ => pair_nonneg w l hw hl k n)).mp h i (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => pair_nonneg w l hw hl i k)).mp hi j (Finset.mem_univ _)
    · intro h
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      exact h i j
  rw [hsum]
  constructor
  · intro h i j hi hj
    have hp : 0 < w i * w j * l i * l j :=
      mul_pos (mul_pos (mul_pos hi hj) (hl i)) (hl j)
    have hz := h i j
    unfold pairTerm at hz
    have hs : (l i ^ 2 - l j ^ 2) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hz with hc | hs
      · exact (ne_of_gt hp hc).elim
      · exact hs
    have hd : l i ^ 2 - l j ^ 2 = 0 := (sq_eq_zero_iff).mp hs
    nlinarith [hl i, hl j]
  · intro h i j
    by_cases hi : w i = 0
    · simp [pairTerm, hi]
    by_cases hj : w j = 0
    · simp [pairTerm, hj]
    have hli : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
    have hlj : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hj)
    simp [pairTerm, h i j hli hlj]

end EmitterDelayMoments
