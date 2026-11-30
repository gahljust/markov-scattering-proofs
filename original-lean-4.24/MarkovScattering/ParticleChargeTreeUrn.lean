import MarkovScattering.ParticleChargeTree
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Equal weight on full histories by the Pólya law and independent line
orders. The Prüfer decoding itself is a separate combinatorial bijection. -/
namespace MarkovScattering.ParticleChargeTree.Urn

open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def bump (w : I → ℕ) (i : I) : I → ℕ := Function.update w i (w i + 1)

def capital (w : I → ℕ) : ℕ := ∑ i, (w i + 2)

def orderCount (w : I → ℕ) : ℕ := ∏ i, (w i + 1).factorial

def finalCounts (w : I → ℕ) : List I → I → ℕ
  | [] => w
  | i :: tail => finalCounts (bump w i) tail

def step (w : I → ℕ) (i : I) : ℝ := (w i + 2 : ℕ) / (capital w : ℝ)

def wordProbability (w : I → ℕ) : List I → ℝ
  | [] => 1
  | i :: tail => step w i * wordProbability (bump w i) tail

omit [DecidableEq I] in
theorem step_positive (w : I → ℕ) (i : I) : 0 < step w i := by
  have h : 0 < capital w := lt_of_lt_of_le (by omega : 0 < w i + 2)
    (Finset.single_le_sum (f := fun j => w j + 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  unfold step
  positivity

omit [DecidableEq I] in
theorem step_normalized [Nonempty I] (w : I → ℕ) : ∑ i, step w i = 1 := by
  unfold step
  rw [← Finset.sum_div]
  rw [← Nat.cast_sum]
  change (capital w : ℝ) / (capital w : ℝ) = 1
  have h : 0 < capital w := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact lt_of_lt_of_le (by omega : 0 < w i + 2)
      (Finset.single_le_sum (f := fun j => w j + 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact div_self (by positivity)

private theorem capital_bump (w : I → ℕ) (i : I) : capital (bump w i) = capital w + 1 := by
  have h : (fun j => bump w i j + 2) = Function.update (fun j => w j + 2) i (w i + 1 + 2) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [bump]
    · simp [bump,Function.update_of_ne h]
  rw [capital,h,Finset.sum_update_of_mem (Finset.mem_univ i),capital,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

private theorem orderCount_bump (w : I → ℕ) (i : I) :
    orderCount (bump w i) = (w i + 2) * orderCount w := by
  have h : (fun j => (bump w i j + 1).factorial) =
      Function.update (fun j => (w j + 1).factorial) i ((w i + 1 + 1).factorial) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [bump]
    · simp [bump,Function.update_of_ne h]
  rw [orderCount,h,Finset.prod_update_of_mem (Finset.mem_univ i),orderCount,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase, Nat.factorial_succ, mul_assoc]

omit [DecidableEq I] in
private theorem orderCount_pos (w : I → ℕ) : 0 < orderCount w :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)

/-- The denominator depends only on the number of draws. The numerator
is the ratio of the final and initial products of local factorials. -/
theorem wordProbability_formula (w : I → ℕ) (word : List I) :
    wordProbability w word = (orderCount (finalCounts w word) : ℝ) /
      ((orderCount w : ℝ) * ((capital w).ascFactorial word.length : ℝ)) := by
  induction word generalizing w with
  | nil =>
    simp [wordProbability,finalCounts, (Nat.ne_of_gt (orderCount_pos w))]
  | cons i word ih =>
    rw [wordProbability, ih, finalCounts, step, List.length_cons, Nat.add_comm word.length 1,
      ← Nat.ascFactorial_mul_ascFactorial (capital w) 1 word.length,
      capital_bump, orderCount_bump, Nat.ascFactorial_succ, Nat.ascFactorial_zero,
      Nat.add_zero, Nat.mul_one]
    push_cast
    have h : 0 < capital w := lt_of_lt_of_le (by omega : 0 < w i + 2)
      (Finset.single_le_sum (f := fun j => w j + 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have hc : (capital w : ℝ) ≠ 0 := by positivity
    have ho : (orderCount w : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (orderCount_pos w))
    have ha : ((capital w + 1).ascFactorial word.length : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.ascFactorial_pos _ _)
    have hr : (w i : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Each specified choice of local orders is sampled uniformly, independently
after the urn word. The factorials cancel for every such full history. -/
theorem history_equiprobability (word : List I) :
    wordProbability (fun _ => 0) word / (orderCount (finalCounts (fun _ => 0) word) : ℝ) =
      1 / (((2 * Fintype.card I).ascFactorial word.length : ℕ) : ℝ) := by
  have ho : (orderCount (fun _ : I => 0)) = 1 := by simp [orderCount]
  have hcap : capital (fun _ : I => 0) = 2 * Fintype.card I := by simp [capital, mul_comm]
  have hf : (orderCount (finalCounts (fun _ => 0) word) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (orderCount_pos _))
  rw [wordProbability_formula, ho, hcap]
  push_cast
  rw [one_mul, div_div, mul_comm, ← div_div, div_self hf]

/-- For a fixed Prüfer prefix and photon-host suffix, the word length
is L-2+n. This identifies the reciprocal closed topology count. -/
theorem topology_history_probability (L n : ℕ) (hL : 2 ≤ L)
    (word : List (Fin L)) (hlen : word.length = L - 2 + n) :
    wordProbability (fun _ => 0) word / (orderCount (finalCounts (fun _ => 0) word) : ℝ) =
      (((2*L-1).factorial : ℕ) : ℝ) / (((3*L+n-3).factorial : ℕ) : ℝ) := by
  rw [history_equiprobability, Fintype.card_fin, hlen]
  have hnum : 2*L + (L-2+n)-1 = 3*L+n-3 := by omega
  have h := Nat.factorial_mul_ascFactorial' (2*L) (L-2+n) (by omega)
  rw [hnum] at h
  rw [← h, Nat.cast_mul]
  have hf : ((2*L-1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simpa only [mul_one] using
    (mul_div_mul_left (1 : ℝ) (((2*L).ascFactorial (L-2+n) : ℕ) : ℝ) hf).symm

/-- With four lines and no external photons, a common starting urn weight
must be two to make the star and path histories equiprobable. The first
Prüfer letters agree for a star and differ for a path. -/
theorem star_path_equal_iff (a : ℝ) (ha : 0 < a) :
    (a + 1) / (24 * (4*a + 1)) = a / (16 * (4*a + 1)) ↔ a = 2 := by
  constructor
  · intro h
    have hd : 4*a + 1 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hd] at h
    linarith
  · rintro rfl
    norm_num

end
end MarkovScattering.ParticleChargeTree.Urn
