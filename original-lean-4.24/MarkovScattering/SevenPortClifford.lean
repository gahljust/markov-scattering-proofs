import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.BigOperators

/-! The port-flip operators of `n` ports and the operator `D(vp, vm)` whose square is the
quadratic form `Σ_A vp A * vm A`.

A state is a function `Fin n → Bool` (`true` is the plus sign). Operators are linear maps of
the space of coefficient functions `(Fin n → Bool) → R` over any commutative ring `R`
(`Module.End R _`), so products are compositions. The lowering operator of port `A` sends the
state `x` with `x A = true` to the state with port `A` set to `false`, with the sign
`(-1)^(number of ports B < A with x B = true)`, and kills the states with `x A = false`; the
raising operator is its transpose. The file proves:

* the anticommutation relations of the lowering and raising operators;
* `D vp vm * D vp vm = Q vp vm • 1`, and `D v * D w + D w * D v` is the bilinear form times
  the identity, with `D` additive in the amplitudes;
* every raise and lower changes the number of plus signs by one, so `D` exchanges the functions
  supported on an even number of minus signs with those supported on an odd number;
* without the signs the flip operators of different ports commute, while with the signs the
  raising operators of two ports anticommute (the holonomy `-1` around the square of two
  ports). -/

namespace MarkovScattering.SevenPortClifford

open Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Number of ports `B < A` with a plus sign in the state `x`. -/
def cnt (x : Fin n → Bool) (A : Fin n) : ℕ :=
  (univ.filter fun B : Fin n => B < A ∧ x B = true).card

/-- The Jordan-Wigner sign of port `A` in the state `x`. -/
def sgn (R : Type*) [CommRing R] (x : Fin n → Bool) (A : Fin n) : R := (-1) ^ cnt x A

lemma sgn_mul_self (x : Fin n → Bool) (A : Fin n) : sgn R x A * sgn R x A = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma cnt_update_lt {A B : Fin n} (h : B < A) (x : Fin n → Bool) (v : Bool) :
    cnt (Function.update x A v) B = cnt x B := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro C _
  by_cases hC : C < B
  · simp [hC, Function.update_of_ne (ne_of_lt (hC.trans h))]
  · simp [hC]

lemma cnt_update_gt {A B : Fin n} (h : A < B) (x : Fin n → Bool) (hx : x A = false) :
    cnt (Function.update x A true) B = cnt x B + 1 := by
  unfold cnt
  have hA : A ∉ univ.filter fun C : Fin n => C < B ∧ x C = true := by simp [hx]
  rw [← Finset.card_insert_of_notMem hA]
  congr 1
  ext C
  by_cases hCA : C = A
  · subst hCA; simp [h]
  · simp [hCA]

lemma sgn_update {A B : Fin n} (hAB : A ≠ B) (x : Fin n → Bool) (v : Bool) :
    sgn R (Function.update x A v) B =
      if A < B ∧ v ≠ x A then - sgn R x B else sgn R x B := by
  rcases lt_or_gt_of_ne hAB with h | h
  · have hn : ¬ B ≤ A := not_le.2 h
    cases hxA : x A <;> cases v
    · have : Function.update x A false = x := by
        simp [hxA]
      simp [this]
    · simp only [sgn, cnt_update_gt h x hxA, pow_succ]
      simp [hn]
    · have h1 : (Function.update x A false) A = false := by simp
      have h2 := cnt_update_gt h (Function.update x A false) h1
      have h3 : Function.update (Function.update x A false) A true = x := by
        rw [Function.update_idem]
        simp [hxA]
      rw [h3] at h2
      simp only [sgn, h2, pow_succ]
      simp [hn]
    · have : Function.update x A true = x := by
        simp [hxA]
      simp [this]
  · have : ¬ A < B := not_lt.2 h.le
    simp [this, sgn, cnt_update_lt h]

lemma sgn_update_self (x : Fin n → Bool) (A : Fin n) (v : Bool) :
    sgn R (Function.update x A v) A = sgn R x A := by
  unfold sgn cnt
  congr 2
  apply Finset.filter_congr
  intro C _
  by_cases hC : C < A
  · simp [hC, Function.update_of_ne (ne_of_lt hC)]
  · simp [hC]

/-- The lowering operator of port `A`: it sets port `A` from plus to minus, with the
Jordan-Wigner sign, and kills the states with a minus sign at `A`. -/
def lower (A : Fin n) : Module.End R ((Fin n → Bool) → R) where
  toFun f := fun y => if y A = false then sgn R y A * f (Function.update y A true) else 0
  map_add' f g := by
    ext y
    by_cases h : y A = false <;> simp [h, mul_add]
  map_smul' c f := by
    ext y
    by_cases h : y A = false <;> simp [h, mul_left_comm]

/-- The raising operator of port `A`: the transpose of `lower A`. -/
def raise (A : Fin n) : Module.End R ((Fin n → Bool) → R) where
  toFun f := fun x => if x A = true then sgn R x A * f (Function.update x A false) else 0
  map_add' f g := by
    ext y
    by_cases h : y A = true <;> simp [h, mul_add]
  map_smul' c f := by
    ext y
    by_cases h : y A = true <;> simp [h, mul_left_comm]

lemma lower_apply (A : Fin n) (f : (Fin n → Bool) → R) (y : Fin n → Bool) :
    lower A f y = if y A = false then sgn R y A * f (Function.update y A true) else 0 := rfl

lemma raise_apply (A : Fin n) (f : (Fin n → Bool) → R) (y : Fin n → Bool) :
    raise A f y = if y A = true then sgn R y A * f (Function.update y A false) else 0 := rfl

lemma lower_mul_self (A : Fin n) : lower A * lower A = (0 : Module.End R ((Fin n → Bool) → R)) := by
  ext f y
  simp [lower_apply]

lemma raise_mul_self (A : Fin n) : raise A * raise A = (0 : Module.End R ((Fin n → Bool) → R)) := by
  ext f y
  simp [raise_apply]

lemma lower_raise_same (A : Fin n) :
    lower A * raise A + raise A * lower A = (1 : Module.End R ((Fin n → Bool) → R)) := by
  ext f y
  have := sgn_mul_self (R := R) y A
  cases h : y A
  · have e : Function.update y A false = y := by simp [h]
    simp [lower_apply, raise_apply, h, sgn_update_self, ← mul_assoc, this, e]
  · have e : Function.update y A true = y := by simp [h]
    simp [lower_apply, raise_apply, h, sgn_update_self, ← mul_assoc, this, e]

lemma lower_raise_ne {A B : Fin n} (h : A ≠ B) :
    lower A * raise B + raise B * lower A = (0 : Module.End R ((Fin n → Bool) → R)) := by
  ext f y
  have hc := Function.update_comm h true false y
  have e1 : Function.update y A true B = y B := Function.update_of_ne h.symm _ _
  have e2 : Function.update y B false A = y A := Function.update_of_ne h _ _
  cases ha : y A <;> cases hb : y B <;>
    simp [lower_apply, raise_apply, ha, hb, e1, e2, sgn_update h, sgn_update h.symm, hc]
  all_goals
    rcases lt_or_gt_of_ne h with hl | hl <;> simp [hl, not_lt.2 hl.le] <;> ring

lemma lower_lower_ne {A B : Fin n} (h : A ≠ B) :
    lower A * lower B + lower B * lower A = (0 : Module.End R ((Fin n → Bool) → R)) := by
  ext f y
  have hc := Function.update_comm h true true y
  have e1 : Function.update y A true B = y B := Function.update_of_ne h.symm _ _
  have e2 : Function.update y B true A = y A := Function.update_of_ne h _ _
  cases ha : y A <;> cases hb : y B <;>
    simp [lower_apply, ha, hb, e1, e2, sgn_update h, sgn_update h.symm, hc]
  all_goals
    rcases lt_or_gt_of_ne h with hl | hl <;> simp [hl, not_lt.2 hl.le] <;> ring

lemma raise_raise_ne {A B : Fin n} (h : A ≠ B) :
    raise A * raise B + raise B * raise A = (0 : Module.End R ((Fin n → Bool) → R)) := by
  ext f y
  have hc := Function.update_comm h false false y
  have e1 : Function.update y A false B = y B := Function.update_of_ne h.symm _ _
  have e2 : Function.update y B false A = y A := Function.update_of_ne h _ _
  cases ha : y A <;> cases hb : y B <;>
    simp [raise_apply, ha, hb, e1, e2, sgn_update h, sgn_update h.symm, hc]
  all_goals
    rcases lt_or_gt_of_ne h with hl | hl <;> simp [hl, not_lt.2 hl.le] <;> ring

/-- **S1, anticommutation.** `lower A * raise B + raise B * lower A = δ_{AB}`. -/
theorem lower_raise_anticomm (A B : Fin n) :
    lower A * raise B + raise B * lower A =
      (if A = B then 1 else 0 : Module.End R ((Fin n → Bool) → R)) := by
  by_cases h : A = B
  · subst h; simpa using lower_raise_same A
  · simpa [h] using lower_raise_ne h

/-- **S1, anticommutation.** `lower A * lower B + lower B * lower A = 0`. -/
theorem lower_lower_anticomm (A B : Fin n) :
    lower A * lower B + lower B * lower A = (0 : Module.End R ((Fin n → Bool) → R)) := by
  by_cases h : A = B
  · subst h; simp [lower_mul_self]
  · exact lower_lower_ne h

/-- **S1, anticommutation.** `raise A * raise B + raise B * raise A = 0`. -/
theorem raise_raise_anticomm (A B : Fin n) :
    raise A * raise B + raise B * raise A = (0 : Module.End R ((Fin n → Bool) → R)) := by
  by_cases h : A = B
  · subst h; simp [raise_mul_self]
  · exact raise_raise_ne h

/-- The single-port term `vp A • raise A + vm A • lower A`. -/
def term (vp vm : Fin n → R) (A : Fin n) : Module.End R ((Fin n → Bool) → R) :=
  vp A • raise A + vm A • lower A

/-- The operator `D vp vm = Σ_A (vp A • raise A + vm A • lower A)`. -/
def D (vp vm : Fin n → R) : Module.End R ((Fin n → Bool) → R) := ∑ A, term vp vm A

/-- The quadratic form `Q vp vm = Σ_A vp A * vm A`. -/
def Q (vp vm : Fin n → R) : R := ∑ A, vp A * vm A

lemma term_anticomm (vp vm wp wm : Fin n → R) (A B : Fin n) :
    term vp vm A * term wp wm B + term wp wm B * term vp vm A =
      (if A = B then vp A * wm A + vm A * wp A else 0) • (1 : Module.End R ((Fin n → Bool) → R)) := by
  have e : term vp vm A * term wp wm B + term wp wm B * term vp vm A =
      (vp A * wp B) • (raise A * raise B + raise B * raise A) +
      (vp A * wm B) • (lower B * raise A + raise A * lower B) +
      (vm A * wp B) • (lower A * raise B + raise B * lower A) +
      (vm A * wm B) • (lower A * lower B + lower B * lower A) := by
    unfold term
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [e, raise_raise_anticomm, lower_lower_anticomm, lower_raise_anticomm,
    lower_raise_anticomm]
  by_cases h : A = B
  · subst h; simp; module
  · have h' : B ≠ A := Ne.symm h
    simp [h, h']

/-- **S1.** `D` is additive in the amplitudes. -/
theorem D_add (vp vm wp wm : Fin n → R) :
    D (vp + wp) (vm + wm) = D vp vm + D wp wm := by
  unfold D
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  unfold term
  simp only [Pi.add_apply, add_smul]
  module

/-- **S1, bilinear form (statement S1 of the note, polarised).** `D v * D w + D w * D v = (Σ_A (vp A wm A + wp A vm A)) • 1`. -/
theorem D_anticomm (vp vm wp wm : Fin n → R) :
    D vp vm * D wp wm + D wp wm * D vp vm =
      (∑ A, (vp A * wm A + wp A * vm A)) • (1 : Module.End R ((Fin n → Bool) → R)) := by
  unfold D
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun B A => term wp wm B * term vp vm A),
    ← Finset.sum_add_distrib, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_add_distrib]
  simp only [term_anticomm]
  rw [← Finset.sum_smul]
  simp [Finset.sum_ite_eq, mul_comm]

lemma term_sq (vp vm : Fin n → R) (A : Fin n) :
    term vp vm A * term vp vm A = (vp A * vm A) • (1 : Module.End R ((Fin n → Bool) → R)) := by
  have e : term vp vm A * term vp vm A = (vp A * vp A) • (raise A * raise A) +
      (vp A * vm A) • (raise A * lower A + lower A * raise A) + (vm A * vm A) • (lower A * lower A) := by
    unfold term
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [e, raise_mul_self, lower_mul_self, add_comm (raise A * lower A), lower_raise_same]
  simp

lemma sum_term_sq (vp vm : Fin n → R) (s : Finset (Fin n)) :
    (∑ A ∈ s, term vp vm A) * (∑ A ∈ s, term vp vm A) =
      (∑ A ∈ s, vp A * vm A) • (1 : Module.End R ((Fin n → Bool) → R)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hcross : term vp vm a * (∑ A ∈ s, term vp vm A) + (∑ A ∈ s, term vp vm A) * term vp vm a = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro A hA
      have hne : a ≠ A := fun h => ha (h ▸ hA)
      rw [term_anticomm]
      simp [hne]
    calc (term vp vm a + ∑ A ∈ s, term vp vm A) * (term vp vm a + ∑ A ∈ s, term vp vm A)
        = term vp vm a * term vp vm a + (term vp vm a * (∑ A ∈ s, term vp vm A) +
          (∑ A ∈ s, term vp vm A) * term vp vm a) +
          (∑ A ∈ s, term vp vm A) * (∑ A ∈ s, term vp vm A) := by
          simp only [add_mul, mul_add]; abel
      _ = _ := by rw [hcross, ih, term_sq]; simp [add_smul]

/-- **S1.** `D vp vm * D vp vm = Q vp vm • 1`. -/
theorem D_sq (vp vm : Fin n → R) :
    D vp vm * D vp vm = Q vp vm • (1 : Module.End R ((Fin n → Bool) → R)) :=
  sum_term_sq vp vm Finset.univ

/-! ### Parity -/

/-- Number of ports of the state `x` carrying the sign `b`. -/
def signCount (b : Bool) (x : Fin n → Bool) : ℕ := (univ.filter fun C : Fin n => x C = b).card

/-- Setting a port to `c`, when it carried the other sign `d`, adds one sign `c`. -/
lemma signCount_update_new {c d : Bool} (hcd : c ≠ d) (x : Fin n → Bool) (A : Fin n)
    (hx : x A = d) : signCount c (Function.update x A c) = signCount c x + 1 := by
  unfold signCount
  have hA : A ∉ univ.filter fun C : Fin n => x C = c := by simp [hx, hcd.symm]
  rw [← Finset.card_insert_of_notMem hA]
  congr 1
  ext C
  by_cases hC : C = A
  · subst hC; simp
  · simp [hC]

/-- Setting a port to `c`, when it carried the other sign `d`, removes one sign `d`. -/
lemma signCount_update_old {c d : Bool} (hcd : c ≠ d) (x : Fin n → Bool) (A : Fin n)
    (hx : x A = d) : signCount d (Function.update x A c) + 1 = signCount d x := by
  unfold signCount
  have hA : A ∉ univ.filter fun C : Fin n => Function.update x A c C = d := by simp [hcd]
  rw [← Finset.card_insert_of_notMem hA]
  congr 1
  ext C
  by_cases hC : C = A
  · subst hC; simp [hx]
  · simp [hC]

/-- A function vanishes outside the set of states satisfying `P`. -/
def SuppOn (f : (Fin n → Bool) → R) (P : (Fin n → Bool) → Prop) : Prop :=
  ∀ x, ¬ P x → f x = 0

lemma suppOn_raise {P Q : (Fin n → Bool) → Prop} (A : Fin n) {f : (Fin n → Bool) → R}
    (hQP : ∀ x, x A = true → ¬ Q x → ¬ P (Function.update x A false)) (hf : SuppOn f P) :
    SuppOn (raise A f) Q := by
  intro x hx
  rw [raise_apply]
  split_ifs with h
  · rw [hf _ (hQP x h hx), mul_zero]
  · rfl

lemma suppOn_lower {P Q : (Fin n → Bool) → Prop} (A : Fin n) {f : (Fin n → Bool) → R}
    (hQP : ∀ x, x A = false → ¬ Q x → ¬ P (Function.update x A true)) (hf : SuppOn f P) :
    SuppOn (lower A f) Q := by
  intro x hx
  rw [lower_apply]
  split_ifs with h
  · rw [hf _ (hQP x h hx), mul_zero]
  · rfl

/-- **S2.** Raising port `A` adds one plus sign: it maps functions supported on `k` plus signs to
functions supported on `k + 1` plus signs. -/
theorem raise_plus_count (A : Fin n) {f : (Fin n → Bool) → R} {k : ℕ}
    (hf : SuppOn f fun x => signCount true x = k) :
    SuppOn (raise A f) fun x => signCount true x = k + 1 := by
  refine suppOn_raise A ?_ hf
  intro x hx hQ hP
  have := signCount_update_old (c := false) (d := true) (by decide) x A hx
  have h2 : signCount true (Function.update x A false) = k := hP
  exact hQ (by omega)

/-- **S2.** Lowering port `A` removes one plus sign: it maps functions supported on `k + 1` plus signs
to functions supported on `k` plus signs. -/
theorem lower_plus_count (A : Fin n) {f : (Fin n → Bool) → R} {k : ℕ}
    (hf : SuppOn f fun x => signCount true x = k + 1) :
    SuppOn (lower A f) fun x => signCount true x = k := by
  refine suppOn_lower A ?_ hf
  intro x hx hQ hP
  have := signCount_update_new (c := true) (d := false) (by decide) x A hx
  have h2 : signCount true (Function.update x A true) = k + 1 := hP
  exact hQ (by omega)

/-- **S2.** `raise A` maps functions supported on an even number of minus signs to functions supported
on an odd number. -/
theorem raise_even_odd (A : Fin n) {f : (Fin n → Bool) → R}
    (hf : SuppOn f fun x => Even (signCount false x)) :
    SuppOn (raise A f) fun x => Odd (signCount false x) := by
  refine suppOn_raise A ?_ hf
  intro x hx hQ hP
  have := signCount_update_new (c := false) (d := true) (by decide) x A hx
  rw [Nat.not_odd_iff_even] at hQ
  rw [this] at hP
  exact (Nat.not_even_iff_odd.2 (hQ.add_one)) hP

/-- **S2.** `raise A` maps functions supported on an odd number of minus signs to functions supported
on an even number. -/
theorem raise_odd_even (A : Fin n) {f : (Fin n → Bool) → R}
    (hf : SuppOn f fun x => Odd (signCount false x)) :
    SuppOn (raise A f) fun x => Even (signCount false x) := by
  refine suppOn_raise A ?_ hf
  intro x hx hQ hP
  have := signCount_update_new (c := false) (d := true) (by decide) x A hx
  rw [Nat.not_even_iff_odd] at hQ
  rw [this] at hP
  exact (Nat.not_odd_iff_even.2 (hQ.add_one)) hP

/-- **S2.** `lower A` maps functions supported on an even number of minus signs to functions supported
on an odd number. -/
theorem lower_even_odd (A : Fin n) {f : (Fin n → Bool) → R}
    (hf : SuppOn f fun x => Even (signCount false x)) :
    SuppOn (lower A f) fun x => Odd (signCount false x) := by
  refine suppOn_lower A ?_ hf
  intro x hx hQ hP
  have := signCount_update_old (c := true) (d := false) (by decide) x A hx
  rw [Nat.not_odd_iff_even] at hQ
  obtain ⟨m, hm⟩ := hQ
  obtain ⟨k, hk⟩ := hP
  omega

/-- **S2.** `lower A` maps functions supported on an odd number of minus signs to functions supported
on an even number. -/
theorem lower_odd_even (A : Fin n) {f : (Fin n → Bool) → R}
    (hf : SuppOn f fun x => Odd (signCount false x)) :
    SuppOn (lower A f) fun x => Even (signCount false x) := by
  refine suppOn_lower A ?_ hf
  intro x hx hQ hP
  have := signCount_update_old (c := true) (d := false) (by decide) x A hx
  rw [Nat.not_even_iff_odd] at hQ
  obtain ⟨m, hm⟩ := hQ
  obtain ⟨k, hk⟩ := hP
  omega

lemma suppOn_D {P Q : (Fin n → Bool) → Prop} (vp vm : Fin n → R) {f : (Fin n → Bool) → R}
    (hr : ∀ A, SuppOn f P → SuppOn (raise A f) Q) (hl : ∀ A, SuppOn f P → SuppOn (lower A f) Q)
    (hf : SuppOn f P) : SuppOn (D vp vm f) Q := by
  intro x hx
  simp only [D, term, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro A _
  rw [hr A hf x hx, hl A hf x hx]
  simp

/-- **S2 (parity half).** `D` maps functions supported on an even number of minus signs to
functions supported on an odd number. -/
theorem D_even_odd (vp vm : Fin n → R) {f : (Fin n → Bool) → R}
    (hf : SuppOn f fun x => Even (signCount false x)) :
    SuppOn (D vp vm f) fun x => Odd (signCount false x) :=
  suppOn_D vp vm (fun A h => raise_even_odd A h) (fun A h => lower_even_odd A h) hf

/-- **S2 (parity half).** `D` maps functions supported on an odd number of minus signs to
functions supported on an even number. -/
theorem D_odd_even (vp vm : Fin n → R) {f : (Fin n → Bool) → R}
    (hf : SuppOn f fun x => Odd (signCount false x)) :
    SuppOn (D vp vm f) fun x => Even (signCount false x) :=
  suppOn_D vp vm (fun A h => raise_odd_even A h) (fun A h => lower_odd_even A h) hf

/-! ### Without the signs -/

/-- The raising operator of port `A` without the Jordan-Wigner sign. -/
def uraise (A : Fin n) : Module.End R ((Fin n → Bool) → R) where
  toFun f := fun x => if x A = true then f (Function.update x A false) else 0
  map_add' f g := by
    ext y
    by_cases h : y A = true <;> simp [h]
  map_smul' c f := by
    ext y
    by_cases h : y A = true <;> simp [h]

/-- **S7, with the signs.** For two ports, `raise B * raise A = - raise A * raise B`
(the two-port holonomy `-1`; it holds for all `A`, `B`, in particular for `A < B`). -/
theorem raise_swap (A B : Fin n) :
    raise (R := R) B * raise A = -(raise A * raise B) :=
  by
  have h := raise_raise_anticomm (R := R) A B
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **S7, without the signs.** For two different ports the unsigned raising operators commute:
`uraise B * uraise A = uraise A * uraise B`. -/
theorem uraise_swap {A B : Fin n} (h : A ≠ B) :
    uraise (R := R) B * uraise A = uraise A * uraise B := by
  ext f y
  have hc := Function.update_comm h false false y
  have e1 : Function.update y A false B = y B := Function.update_of_ne h.symm _ _
  have e2 : Function.update y B false A = y A := Function.update_of_ne h _ _
  show (if y B = true then (if Function.update y B false A = true then
      f (Function.update (Function.update y B false) A false) else 0) else 0) =
    if y A = true then (if Function.update y A false B = true then
      f (Function.update (Function.update y A false) B false) else 0) else 0
  rw [e1, e2, ← hc]
  by_cases ha : y A = true <;> by_cases hb : y B = true <;> simp [ha, hb]

end MarkovScattering.SevenPortClifford
