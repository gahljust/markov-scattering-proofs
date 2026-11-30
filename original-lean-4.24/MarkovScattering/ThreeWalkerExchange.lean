import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The exchange generator of like walkers (statements of part (xiv) of the exchange chain
paper, and of the exchange-sign note).

A configuration of `k` walkers with internal labels in `α` is a function `Fin k → α`.  A
function `f` of configurations is acted on by a permutation of positions through
`f (c ∘ σ)`.  The sum over the `k (k - 1) / 2` transpositions of `f (c ∘ τ)` is
`swapSum f`.  Two generators are considered on real-valued functions:

* `L f = (k choose 2) f - swapSum f` (the tensor reading, every swap carries the sign `-`);
* `L' f = (k choose 2) f + swapSum f` (the dictionary reading, every swap carries the sign `+`).

For every `k`, on symmetric functions `L = 0` and `L' = k (k - 1)`, and on antisymmetric
functions `L = k (k - 1)` and `L' = 0`.  For `k = 3` a function is mixed when its sum
over the six permutations and its signed sum both vanish; on mixed functions the sum over the
three transpositions is zero, so `L = L' = 3`.  Hence the rates of three like walkers are
`0, 3, 6` on the symmetric, mixed and antisymmetric sectors in the tensor reading and
`6, 3, 0` in the dictionary reading.  For `k = 3` every function is uniquely a sum of a
symmetric, a mixed and an antisymmetric function.  Finally `-L` is the generator of the
continuous-time Markov chain on configurations that swaps a uniformly chosen pair at unit
rate each (the tensor reading): its off-diagonal rates are nonnegative and every row of
rates sums to zero.  Statements about the colour or spin content of these sectors are not
part of this file. -/

open Finset Equiv

namespace MarkovScattering.ThreeWalkerExchange

variable {α : Type*} {k : ℕ}

/-- The set of position pairs `i < j`, one for each transposition. -/
def pairs (k : ℕ) : Finset (Fin k × Fin k) := univ.filter fun p => p.1 < p.2

/-- There are `k choose 2` transpositions. -/
theorem card_pairs (k : ℕ) : (pairs k).card = k.choose 2 := by
  have h1 : (pairs k).card = (univ.filter fun p : Fin k × Fin k => p.2 < p.1).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simpa [pairs] using hp
    · intro p _ q _ h; simpa [Prod.ext_iff, and_comm] using h
    · intro q hq; exact ⟨(q.2, q.1), by simpa [pairs] using hq, rfl⟩
  have h2 : (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).card =
      (pairs k).card + (univ.filter fun p : Fin k × Fin k => p.2 < p.1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [pairs, mem_filter, mem_univ, true_and, mem_union]
      exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
    · unfold pairs; rw [Finset.disjoint_filter]; intro p _ h1 h2; exact absurd h1 (not_lt.2 h2.le)
  have h3 : (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).card = k * k - k := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin k × Fin k)))
      (fun p => p.1 = p.2)
    have e1 : (univ.filter fun p : Fin k × Fin k => p.1 = p.2).card = k := by
      rw [show (univ.filter fun p : Fin k × Fin k => p.1 = p.2) = univ.image (fun i => (i, i)) from
        by ext p; simp [Prod.ext_iff]]
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, ← ne_eq] at this
    omega
  rw [Nat.choose_two_right]
  have : (pairs k).card * 2 = k * (k - 1) := by
    rw [Nat.mul_sub, mul_one]; omega
  omega

/-- The sum over the transpositions of `f (c ∘ τ)`. -/
def swapSum (f : (Fin k → α) → ℝ) (c : Fin k → α) : ℝ :=
  ∑ p ∈ pairs k, f (c ∘ ⇑(swap p.1 p.2))

/-- The exchange generator in the tensor reading: `(k choose 2) f - swapSum f`. -/
def L (f : (Fin k → α) → ℝ) (c : Fin k → α) : ℝ := (k.choose 2 : ℝ) * f c - swapSum f c

/-- The exchange generator in the dictionary reading: `(k choose 2) f + swapSum f`. -/
def L' (f : (Fin k → α) → ℝ) (c : Fin k → α) : ℝ := (k.choose 2 : ℝ) * f c + swapSum f c

/-- `f` is symmetric: unchanged by every transposition of positions. -/
def Sym (f : (Fin k → α) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ c, f (c ∘ ⇑(swap i j)) = f c

/-- `f` is antisymmetric: every transposition changes its sign. -/
def Anti (f : (Fin k → α) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ c, f (c ∘ ⇑(swap i j)) = - f c

theorem swapSum_sym {f : (Fin k → α) → ℝ} (h : Sym f) (c : Fin k → α) :
    swapSum f c = k.choose 2 * f c := by
  unfold swapSum
  rw [Finset.sum_congr rfl (g := fun _ => f c)]
  · simp [card_pairs]
  · intro p hp; exact h _ _ (ne_of_lt (by simpa [pairs] using hp)) c

theorem swapSum_anti {f : (Fin k → α) → ℝ} (h : Anti f) (c : Fin k → α) :
    swapSum f c = - (k.choose 2 * f c) := by
  unfold swapSum
  rw [Finset.sum_congr rfl (g := fun _ => - f c)]
  · simp [card_pairs]
  · intro p hp; exact h _ _ (ne_of_lt (by simpa [pairs] using hp)) c

private theorem two_choose (k : ℕ) : (2 * k.choose 2 : ℝ) = k * (k - 1) := by
  rcases k with _ | k
  · simp
  · have := Nat.choose_two_right (k + 1)
    have h : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]
      have := Nat.even_mul_pred_self (k + 1)
      simp only [Nat.add_sub_cancel] at *
      obtain ⟨r, hr⟩ := this
      rw [hr]; omega
    have h' : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = ((k + 1) * k : ℕ) := by rw [h]
    push_cast at h' ⊢
    linarith

/-- Statement 1, symmetric case (THEOREM-6 (xiv), the rates `0` and `k (k-1)`):
`L f = 0` and `L' f = k (k - 1) f`. -/
theorem L_sym {f : (Fin k → α) → ℝ} (h : Sym f) (c : Fin k → α) :
    L f c = 0 ∧ L' f c = k * (k - 1) * f c := by
  unfold L L'
  rw [swapSum_sym h]
  refine ⟨by ring, ?_⟩
  linear_combination (f c) * two_choose k

/-- Statement 1, antisymmetric case: `L f = k (k - 1) f` and `L' f = 0`. -/
theorem L_anti {f : (Fin k → α) → ℝ} (h : Anti f) (c : Fin k → α) :
    L f c = k * (k - 1) * f c ∧ L' f c = 0 := by
  unfold L L'
  rw [swapSum_anti h]
  refine ⟨?_, by ring⟩
  linear_combination (f c) * two_choose k

/-! ### Three walkers -/

/-- The sum of `f (c ∘ σ)` over all six permutations. -/
def permSum (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) : ℝ :=
  ∑ σ : Perm (Fin 3), f (c ∘ ⇑σ)

/-- The signed sum of `f (c ∘ σ)` over all six permutations. -/
def signSum (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) : ℝ :=
  ∑ σ : Perm (Fin 3), ((Perm.sign σ : ℤ) : ℝ) * f (c ∘ ⇑σ)

/-- `f` is mixed (for three walkers): both sums vanish. -/
def Mixed (f : (Fin 3 → α) → ℝ) : Prop :=
  (∀ c, permSum f c = 0) ∧ ∀ c, signSum f c = 0

/-- A 3-cycle. -/
abbrev cyc1 : Perm (Fin 3) := swap 0 1 * swap 1 2
/-- The inverse 3-cycle. -/
abbrev cyc2 : Perm (Fin 3) := swap 1 2 * swap 0 1

private theorem univ_perm3 : (univ : Finset (Perm (Fin 3))) =
    {1, swap 0 1, swap 0 2, swap 1 2, cyc1, cyc2} := by
  decide

private theorem perm3_sum {M : Type*} [AddCommMonoid M] (g : Perm (Fin 3) → M) :
    ∑ σ, g σ = g 1 + g (swap 0 1) + g (swap 0 2) + g (swap 1 2) + g (cyc1)
      + g (cyc2) := by
  rw [univ_perm3]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private theorem sign_swap' {a b : Fin 3} (h : a ≠ b) : ((Perm.sign (swap a b) : ℤ) : ℝ) = -1 := by
  rw [Perm.sign_swap h]; simp

private theorem sign_c1 : ((Perm.sign (cyc1) : ℤ) : ℝ) = 1 := by
  unfold cyc1; rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; simp

private theorem sign_c2 : ((Perm.sign (cyc2) : ℤ) : ℝ) = 1 := by
  unfold cyc2; rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; simp

private theorem pairs_three : pairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide

theorem swapSum_three (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) :
    swapSum f c = f (c ∘ ⇑(swap 0 1)) + f (c ∘ ⇑(swap 0 2)) + f (c ∘ ⇑(swap 1 2)) := by
  unfold swapSum
  rw [pairs_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

theorem permSum_eq (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) :
    permSum f c = f c + swapSum f c + f (c ∘ ⇑(cyc1))
      + f (c ∘ ⇑(cyc2)) := by
  unfold permSum
  rw [perm3_sum, swapSum_three]
  simp only [Perm.coe_one, Function.comp_id]
  ring

theorem signSum_eq (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) :
    signSum f c = f c - swapSum f c + f (c ∘ ⇑(cyc1))
      + f (c ∘ ⇑(cyc2)) := by
  unfold signSum
  rw [perm3_sum, swapSum_three, sign_swap' (by decide), sign_swap' (by decide),
    sign_swap' (by decide), sign_c1, sign_c2]
  simp only [map_one, Units.val_one, Int.cast_one, Perm.coe_one, Function.comp_id]
  ring

/-- Statement 2 (THEOREM-6 (xiv), the mixed sector): for a mixed function the sum over the
three transpositions vanishes. -/
theorem swapSum_mixed {f : (Fin 3 → α) → ℝ} (h : Mixed f) (c : Fin 3 → α) :
    swapSum f c = 0 := by
  have h1 := permSum_eq f c
  have h2 := signSum_eq f c
  rw [h.1 c] at h1
  rw [h.2 c] at h2
  linarith

/-- Statement 2: on a mixed function both generators equal `3`. -/
theorem L_mixed {f : (Fin 3 → α) → ℝ} (h : Mixed f) (c : Fin 3 → α) :
    L f c = 3 * f c ∧ L' f c = 3 * f c := by
  unfold L L'
  rw [swapSum_mixed h]
  norm_num [Nat.choose]

/-- Statement 2, summary: rates `0, 3, 6` in the tensor reading and `6, 3, 0` in the
dictionary reading on the symmetric, mixed and antisymmetric sectors of three walkers. -/
theorem rates_three (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) :
    (Sym f → L f c = 0 * f c ∧ L' f c = 6 * f c) ∧
    (Mixed f → L f c = 3 * f c ∧ L' f c = 3 * f c) ∧
    (Anti f → L f c = 6 * f c ∧ L' f c = 0 * f c) := by
  refine ⟨fun h => ?_, fun h => L_mixed h c, fun h => ?_⟩
  · obtain ⟨a, b⟩ := L_sym h c; rw [a, b]; norm_num
  · obtain ⟨a, b⟩ := L_anti h c; rw [a, b]; norm_num

/-! ### Decomposition for three walkers -/

private theorem sym_perm {f : (Fin k → α) → ℝ} (h : Sym f) (σ : Perm (Fin k)) :
    ∀ c, f (c ∘ ⇑σ) = f c := by
  induction σ using Perm.swap_induction_on with
  | one => intro c; rfl
  | swap_mul σ x y hxy ih =>
    intro c
    have : c ∘ ⇑(swap x y * σ) = (c ∘ ⇑(swap x y)) ∘ ⇑σ := rfl
    rw [this, ih, h x y hxy c]

private theorem anti_perm {f : (Fin k → α) → ℝ} (h : Anti f) (σ : Perm (Fin k)) :
    ∀ c, f (c ∘ ⇑σ) = ((Perm.sign σ : ℤ) : ℝ) * f c := by
  induction σ using Perm.swap_induction_on with
  | one => intro c; simp
  | swap_mul σ x y hxy ih =>
    intro c
    have : c ∘ ⇑(swap x y * σ) = (c ∘ ⇑(swap x y)) ∘ ⇑σ := rfl
    rw [this, ih, h x y hxy c, Perm.sign_mul, Perm.sign_swap hxy]
    simp

private theorem sum_sign3 : ∑ σ : Perm (Fin 3), ((Perm.sign σ : ℤ) : ℝ) = 0 := by
  rw [perm3_sum, sign_swap' (by decide), sign_swap' (by decide), sign_swap' (by decide),
    sign_c1, sign_c2]
  simp

private theorem sum_sign3_sq : ∑ σ : Perm (Fin 3), ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 6 := by
  rw [perm3_sum, sign_swap' (by decide), sign_swap' (by decide), sign_swap' (by decide),
    sign_c1, sign_c2]
  simp only [map_one, Units.val_one, Int.cast_one]
  norm_num

theorem permSum_sym {f : (Fin 3 → α) → ℝ} (h : Sym f) (c : Fin 3 → α) :
    permSum f c = 6 * f c ∧ signSum f c = 0 := by
  have : ∀ σ : Perm (Fin 3), f (c ∘ ⇑σ) = f c := fun σ => sym_perm h σ c
  constructor
  · simp only [permSum, this, Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num [Nat.factorial]
  · simp only [signSum, this, ← Finset.sum_mul, sum_sign3, zero_mul]

theorem permSum_anti {f : (Fin 3 → α) → ℝ} (h : Anti f) (c : Fin 3 → α) :
    permSum f c = 0 ∧ signSum f c = 6 * f c := by
  have : ∀ σ : Perm (Fin 3), f (c ∘ ⇑σ) = ((Perm.sign σ : ℤ) : ℝ) * f c :=
    fun σ => anti_perm h σ c
  constructor
  · simp only [permSum, this, ← Finset.sum_mul, sum_sign3, zero_mul]
  · simp only [signSum, this]
    rw [Finset.sum_congr rfl (g := fun σ => (((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ)) * f c)
      (fun σ _ => by ring), ← Finset.sum_mul, sum_sign3_sq]

/-- The symmetric part `(1/6) ∑ f ∘ σ`. -/
noncomputable def symPart (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) : ℝ := permSum f c / 6

/-- The antisymmetric part `(1/6) ∑ sgn σ · f ∘ σ`. -/
noncomputable def antiPart (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) : ℝ := signSum f c / 6

/-- The mixed part, the remainder. -/
noncomputable def mixedPart (f : (Fin 3 → α) → ℝ) (c : Fin 3 → α) : ℝ :=
  f c - symPart f c - antiPart f c

private theorem permSum_comp (f : (Fin 3 → α) → ℝ) (τ : Perm (Fin 3)) (c : Fin 3 → α) :
    permSum f (c ∘ ⇑τ) = permSum f c := by
  unfold permSum
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)

private theorem sign_sq (τ : Perm (Fin 3)) :
    ((Perm.sign τ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]

private theorem signSum_comp (f : (Fin 3 → α) → ℝ) (τ : Perm (Fin 3)) (c : Fin 3 → α) :
    signSum f (c ∘ ⇑τ) = ((Perm.sign τ : ℤ) : ℝ) * signSum f c := by
  unfold signSum
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_))
  have h1 : (Perm.sign (τ * σ) : ℤ) = Perm.sign τ * Perm.sign σ := by simp
  have e : f ((c ∘ ⇑τ) ∘ ⇑σ) = f (c ∘ ⇑(τ * σ)) := rfl
  have e' : f (c ∘ ⇑τ ∘ ⇑σ) = f (c ∘ ⇑(τ * σ)) := rfl
  simp only [Equiv.coe_mulLeft, h1, e]
  push_cast
  linear_combination (((Perm.sign σ : ℤ) : ℝ) * f (c ∘ ⇑(τ * σ))) * (-(sign_sq τ))
    + (((Perm.sign σ : ℤ) : ℝ) * (1 - ((Perm.sign τ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ))) * e'

theorem symPart_sym (f : (Fin 3 → α) → ℝ) : Sym (symPart f) := by
  intro i j _ c
  simp only [symPart, permSum_comp]

theorem antiPart_anti (f : (Fin 3 → α) → ℝ) : Anti (antiPart f) := by
  intro i j hij c
  simp only [antiPart, signSum_comp, Perm.sign_swap hij]
  simp
  ring

private theorem permSum_sub (f g : (Fin 3 → α) → ℝ) (c : Fin 3 → α) :
    permSum (fun d => f d - g d) c = permSum f c - permSum g c := by
  simp only [permSum, Finset.sum_sub_distrib]

private theorem signSum_sub (f g : (Fin 3 → α) → ℝ) (c : Fin 3 → α) :
    signSum (fun d => f d - g d) c = signSum f c - signSum g c := by
  simp only [signSum, mul_sub, Finset.sum_sub_distrib]

theorem mixedPart_mixed (f : (Fin 3 → α) → ℝ) : Mixed (mixedPart f) := by
  have hs := permSum_sym (symPart_sym f)
  have ha := permSum_anti (antiPart_anti f)
  have e : mixedPart f = fun d => (f d - symPart f d) - antiPart f d := rfl
  constructor
  · intro c
    rw [e, permSum_sub, permSum_sub, (hs c).1, (ha c).1]
    simp only [symPart]; ring
  · intro c
    rw [e, signSum_sub, signSum_sub, (hs c).2, (ha c).2]
    simp only [antiPart]; ring

/-- Statement 3 (existence): for three walkers every function is the sum of a symmetric, a
mixed and an antisymmetric function. -/
theorem decomposition (f : (Fin 3 → α) → ℝ) :
    ∃ s m a : (Fin 3 → α) → ℝ, Sym s ∧ Mixed m ∧ Anti a ∧ ∀ c, f c = s c + m c + a c :=
  ⟨symPart f, mixedPart f, antiPart f, symPart_sym f, mixedPart_mixed f, antiPart_anti f,
    fun c => by simp only [mixedPart]; ring⟩

/-- Statement 3 (uniqueness): the symmetric, mixed and antisymmetric parts are unique. -/
theorem decomposition_unique {s m a s' m' a' : (Fin 3 → α) → ℝ}
    (hs : Sym s) (hm : Mixed m) (ha : Anti a) (hs' : Sym s') (hm' : Mixed m') (ha' : Anti a')
    (h : ∀ c, s c + m c + a c = s' c + m' c + a' c) :
    s = s' ∧ m = m' ∧ a = a' := by
  -- the difference of the two decompositions
  have hp : ∀ c, permSum s c + permSum m c + permSum a c
      = permSum s' c + permSum m' c + permSum a' c := by
    intro c
    have := congrArg (fun F => permSum F c) (funext h : (fun c => s c + m c + a c) =
      fun c => s' c + m' c + a' c)
    simpa [permSum, Finset.sum_add_distrib] using this
  have hq : ∀ c, signSum s c + signSum m c + signSum a c
      = signSum s' c + signSum m' c + signSum a' c := by
    intro c
    have := congrArg (fun F => signSum F c) (funext h : (fun c => s c + m c + a c) =
      fun c => s' c + m' c + a' c)
    simpa [signSum, mul_add, Finset.sum_add_distrib] using this
  have e1 : s = s' := by
    funext c
    have := hp c
    rw [(permSum_sym hs c).1, hm.1 c, (permSum_anti ha c).1, (permSum_sym hs' c).1, hm'.1 c,
      (permSum_anti ha' c).1] at this
    linarith
  have e3 : a = a' := by
    funext c
    have := hq c
    rw [(permSum_sym hs c).2, hm.2 c, (permSum_anti ha c).2, (permSum_sym hs' c).2, hm'.2 c,
      (permSum_anti ha' c).2] at this
    linarith
  refine ⟨e1, ?_, e3⟩
  funext c
  have := h c
  rw [e1, e3] at this
  linarith

/-! ### The Markov chain -/

section Chain

variable [Fintype α] [DecidableEq α]

/-- Rate of the walk that swaps a uniformly chosen pair at unit rate each, from configuration
`c` to `c'`: the number of transpositions taking `c` to `c'`, minus the total number
`k choose 2` on the diagonal. -/
noncomputable def rate (c c' : Fin k → α) : ℝ :=
  (∑ p ∈ pairs k, if c ∘ ⇑(swap p.1 p.2) = c' then (1 : ℝ) else 0)
    - if c = c' then (k.choose 2 : ℝ) else 0

omit [Fintype α] in
/-- Statement 4 (tensor reading): the off-diagonal rates are nonnegative. -/
theorem rate_nonneg {c c' : Fin k → α} (h : c ≠ c') : 0 ≤ rate c c' := by
  unfold rate
  rw [if_neg h, sub_zero]
  exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num

/-- Statement 4 (tensor reading; THEOREM-6 (xiv), generator `C(k,2) - sum of swaps`): every row of rates sums to zero. -/
theorem rate_row_sum (c : Fin k → α) : ∑ c', rate c c' = 0 := by
  unfold rate
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp [card_pairs]

/-- Statement 4 (tensor reading): the generator `f ↦ ∑ c', rate c c' f c'` of the chain is
`-L`, where `L` is the tensor-reading exchange generator. -/
theorem rate_generator (f : (Fin k → α) → ℝ) (c : Fin k → α) :
    ∑ c', rate c c' * f c' = - L f c := by
  unfold rate L swapSum
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

end Chain

end MarkovScattering.ThreeWalkerExchange
