import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The one-flip walk and the reflection walk on the sign cube of `n` ports.

A state is a sign vector `s : Fin n → Bool` (`true` is plus). The one-flip walk flips one
uniformly chosen port. The reflection walk picks an ordered pair of distinct ports and applies
both reflections of that pair, `swap` (the reflection in `e_i - e_j`) and `swapNeg` (the
reflection in `e_i + e_j`), each with weight one half.

For a pair `i ≠ j` exactly one of the two reflections moves a given state, and it flips both
ports. Hence the reflection walk is `(1/2) identity + (1/2) U` and two steps of the one-flip
walk are `(1/n) identity + ((n-1)/n) U`, where `U` flips a uniformly chosen pair of distinct
ports. For `n = 7` these weights are `1/2, 1/2` and `1/7, 6/7`. The file also proves that a
single flip changes the parity of the number of minus signs, so `U` preserves it. -/

namespace MarkovScattering.SevenPortCube

open Finset

variable {n : ℕ}

/-- Flip the sign of port `i`. -/
def flip (i : Fin n) (s : Fin n → Bool) : Fin n → Bool := Function.update s i (!s i)

/-- Flip the signs of ports `i` and `j`. -/
def flip2 (i j : Fin n) (s : Fin n → Bool) : Fin n → Bool := flip i (flip j s)

/-- Exchange the entries at `i` and `j` (reflection in `e_i - e_j`). -/
def swap (i j : Fin n) (s : Fin n → Bool) : Fin n → Bool :=
  fun k => if k = i then s j else if k = j then s i else s k

/-- Exchange and negate the entries at `i` and `j` (reflection in `e_i + e_j`). -/
def swapNeg (i j : Fin n) (s : Fin n → Bool) : Fin n → Bool :=
  fun k => if k = i then !s j else if k = j then !s i else s k

/-- The one-flip walk: flip one uniformly chosen port. -/
def stepW (f : (Fin n → Bool) → ℚ) (s : Fin n → Bool) : ℚ :=
  (1 / (n : ℚ)) * ∑ i, f (flip i s)

/-- Flip a uniformly chosen ordered pair of distinct ports. -/
def stepU (f : (Fin n → Bool) → ℚ) (s : Fin n → Bool) : ℚ :=
  (1 / ((n : ℚ) * ((n : ℚ) - 1))) * ∑ i, ∑ j ∈ univ.erase i, f (flip2 i j s)

/-- The reflection walk: a uniform ordered pair and either reflection of it, weight one half. -/
def stepR (f : (Fin n → Bool) → ℚ) (s : Fin n → Bool) : ℚ :=
  (1 / (2 * (n : ℚ) * ((n : ℚ) - 1))) *
    ∑ i, ∑ j ∈ univ.erase i, (f (swap i j s) + f (swapNeg i j s))

/-- The number of minus signs. -/
def minusCount (s : Fin n → Bool) : ℕ := (univ.filter (fun k => s k = false)).card

/-- Flipping the same port twice returns the state. -/
theorem flip_flip (i : Fin n) (s : Fin n → Bool) : flip i (flip i s) = s := by
  funext k
  by_cases h : k = i <;> simp [flip, Function.update_apply, h]

/-- Flips of different ports commute. -/
theorem flip_comm (i j : Fin n) (s : Fin n → Bool) :
    flip i (flip j s) = flip j (flip i s) := by
  by_cases hij : i = j
  · subst hij; rfl
  · funext k
    by_cases hi : k = i
    · subst hi; simp [flip, Function.update_apply, hij]
    · by_cases hj : k = j <;> simp [flip, Function.update_apply, hi, hj, Ne.symm hij, hij]

/-- For `i ≠ j` and `s i ≠ s j`, `swap` flips both ports and `swapNeg` fixes the state. -/
theorem swap_of_ne {i j : Fin n} (hij : i ≠ j) {s : Fin n → Bool} (h : s i ≠ s j) :
    swap i j s = flip2 i j s ∧ swapNeg i j s = s := by
  constructor
  · funext k
    by_cases hi : k = i
    · subst hi; cases hs : s k <;> cases ht : s j <;> simp_all [swap, flip2, flip]
    · by_cases hj : k = j
      · subst hj; cases hs : s k <;> cases ht : s i <;> simp_all [swap, flip2, flip]
      · simp [swap, flip2, flip, Function.update_apply, hi, hj]
  · funext k
    by_cases hi : k = i
    · subst hi; cases hs : s k <;> cases ht : s j <;> simp_all [swapNeg]
    · by_cases hj : k = j
      · subst hj; cases hs : s k <;> cases ht : s i <;> simp_all [swapNeg]
      · simp [swapNeg, hi, hj]

/-- For `i ≠ j` and `s i = s j`, `swap` fixes the state and `swapNeg` flips both ports. -/
theorem swap_of_eq {i j : Fin n} (hij : i ≠ j) {s : Fin n → Bool} (h : s i = s j) :
    swap i j s = s ∧ swapNeg i j s = flip2 i j s := by
  constructor
  · funext k
    by_cases hi : k = i
    · subst hi; simp [swap, h]
    · by_cases hj : k = j
      · subst hj; simp [swap, h, hi]
      · simp [swap, hi, hj]
  · funext k
    by_cases hi : k = i
    · subst hi; cases hs : s k <;> simp_all [swapNeg, flip2, flip]
    · by_cases hj : k = j
      · subst hj; cases hs : s k <;> simp_all [swapNeg, flip2, flip]
      · simp [swapNeg, flip2, flip, Function.update_apply, hi, hj]

/-- For `i ≠ j`, the two reflections together act as the identity plus the double flip. -/
theorem reflection_pair_sum {M : Type*} [AddCommMonoid M] (f : (Fin n → Bool) → M)
    {i j : Fin n} (hij : i ≠ j) (s : Fin n → Bool) :
    f (swap i j s) + f (swapNeg i j s) = f s + f (flip2 i j s) := by
  by_cases h : s i = s j
  · obtain ⟨h1, h2⟩ := swap_of_eq hij h
    rw [h1, h2]
  · obtain ⟨h1, h2⟩ := swap_of_ne hij h
    rw [h1, h2, add_comm]

/-- The reflection walk is half identity plus half the pair-flip walk. -/
theorem stepR_eq (hn : 2 ≤ n) (f : (Fin n → Bool) → ℚ) (s : Fin n → Bool) :
    stepR f s = (1 / 2) * f s + (1 / 2) * stepU f s := by
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h0 : (n : ℚ) ≠ 0 := by intro h; linarith
  have hsum : ∑ i : Fin n, ∑ j ∈ univ.erase i, (f (swap i j s) + f (swapNeg i j s)) =
      (n : ℚ) * ((n : ℚ) - 1) * f s + ∑ i : Fin n, ∑ j ∈ univ.erase i, f (flip2 i j s) := by
    have : ∀ i : Fin n, ∑ j ∈ univ.erase i, (f (swap i j s) + f (swapNeg i j s)) =
        ((n : ℚ) - 1) * f s + ∑ j ∈ univ.erase i, f (flip2 i j s) := by
      intro i
      rw [Finset.sum_congr rfl (fun j hj => reflection_pair_sum f
        (Finset.ne_of_mem_erase hj).symm s), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this]; simp
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  unfold stepR stepU
  rw [hsum]
  field_simp

/-- Two steps of the one-flip walk are `(1/n)` identity plus `((n-1)/n)` the pair-flip walk. -/
theorem stepW_stepW (hn : 2 ≤ n) (f : (Fin n → Bool) → ℚ) (s : Fin n → Bool) :
    stepW (stepW f) s = (1 / (n : ℚ)) * f s + (((n : ℚ) - 1) / (n : ℚ)) * stepU f s := by
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℚ) - 1 ≠ 0 := by intro h; linarith
  have h0 : (n : ℚ) ≠ 0 := by intro h; linarith
  have key : ∀ i : Fin n, ∑ j, f (flip j (flip i s)) =
      f s + ∑ j ∈ univ.erase i, f (flip2 i j s) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), flip_flip]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold flip2
    rw [flip_comm]
  have hsum : ∑ i : Fin n, ∑ j, f (flip j (flip i s)) =
      (n : ℚ) * f s + ∑ i : Fin n, ∑ j ∈ univ.erase i, f (flip2 i j s) := by
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold stepW stepU
  simp only [← Finset.mul_sum]
  rw [hsum]
  field_simp

/-- For `n = 7` the reflection walk is half identity plus half the pair-flip walk. -/
theorem stepR_seven (f : (Fin 7 → Bool) → ℚ) (s : Fin 7 → Bool) :
    stepR f s = (1 / 2) * f s + (1 / 2) * stepU f s :=
  stepR_eq (by norm_num) f s

/-- For `n = 7` two one-flip steps are `1/7` identity plus `6/7` the pair-flip walk. -/
theorem stepW_stepW_seven (f : (Fin 7 → Bool) → ℚ) (s : Fin 7 → Bool) :
    stepW (stepW f) s = (1 / 7) * f s + (6 / 7) * stepU f s := by
  rw [stepW_stepW (by norm_num)]
  norm_num

/-- Flipping one port changes the number of minus signs by exactly one. -/
theorem minusCount_flip (i : Fin n) (s : Fin n → Bool) :
    minusCount (flip i s) + 1 = minusCount s ∨ minusCount s + 1 = minusCount (flip i s) := by
  unfold minusCount
  cases hs : s i
  · left
    have : univ.filter (fun k => flip i s k = false) = (univ.filter (fun k => s k = false)).erase i := by
      ext k
      by_cases hk : k = i <;> simp [flip, Function.update_apply, hk, hs]
    rw [this, Finset.card_erase_add_one]
    simp [hs]
  · right
    have : univ.filter (fun k => flip i s k = false) =
        insert i (univ.filter (fun k => s k = false)) := by
      ext k
      by_cases hk : k = i <;> simp [flip, Function.update_apply, hk, hs]
    rw [this, Finset.card_insert_of_notMem]
    simp [hs]

/-- Flipping one port changes the parity of the number of minus signs. -/
theorem minusCount_flip_parity (i : Fin n) (s : Fin n → Bool) :
    (minusCount (flip i s)) % 2 ≠ (minusCount s) % 2 := by
  rcases minusCount_flip i s with h | h <;> omega

/-- Flipping two ports preserves the parity of the number of minus signs. -/
theorem minusCount_flip2_parity (i j : Fin n) (s : Fin n → Bool) :
    (minusCount (flip2 i j s)) % 2 = (minusCount s) % 2 := by
  have h1 := minusCount_flip_parity i (flip j s)
  have h2 := minusCount_flip_parity j s
  unfold flip2
  omega

end MarkovScattering.SevenPortCube
