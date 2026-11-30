import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import MarkovScattering.SevenPortClifford

/-! The Ward identity of an internal move on the massive line, and the criterion for a reading
to commute with a port flip.

Part A is abstract. Let `F` be an additive map from `V` to a ring `A` (the frame part), `M` the
mass flip, and put `Dv v = F v + M`. If `T` commutes with every `F v`, then
`Dv v * T = T * Dv v + (M * T - T * M)`. For two-sided inverses `S v` of `Dv v` and
`S (v + k)` of `Dv (v + k)`, the insertion of the frame flip `F k * T` between the two inverses
equals `T * S v - S (v + k) * T - S (v + k) * (M * T - T * M) * S v`. When `T` commutes with `M`
this is the telescoping form, which for `T = 1` is the identity of the line factor. Conversely,
if the telescoping form holds for one pair `v, k` then `T` commutes with `M`.

Part B is in the representation of `n` ports on the functions of sign vectors. A reading is the
operator of multiplication by a function `r` of the sign vector. It commutes with the raising
operator of port `A` plus a unit multiple of the lowering operator (in particular with the sum and
with the difference) if and only if `r` does not depend on the sign of port `A`. Such a reading
commutes with the raising and lowering operators of that port, and with `D vp vm` whenever every
port carrying a nonzero amplitude is one that `r` does not depend on. -/

namespace MarkovScattering.SevenPortWard

/-! ### Part A: the abstract Ward identity -/

section Abstract

variable {A V : Type*} [Ring A] [AddCommGroup V]

/-- The operator `Dv F M v = F v + M`: the frame flip of `v` plus the mass flip. -/
def Dv (F : V →+ A) (M : A) (v : V) : A := F v + M

variable {F : V →+ A} {M T : A}

/-- S8, commutator: if `T` commutes with every frame flip then
`Dv v * T = T * Dv v + (M * T - T * M)`. -/
theorem Dv_mul_comm (hT : ∀ v, T * F v = F v * T) (v : V) :
    Dv F M v * T = T * Dv F M v + (M * T - T * M) := by
  unfold Dv
  rw [add_mul, mul_add, ← hT v]
  abel

/-- S8, the Ward identity with a mass defect: for two-sided inverses `S v` of `Dv v` and
`S (v + k)` of `Dv (v + k)`,
`S (v + k) * (F k * T) * S v = T * S v - S (v + k) * T - S (v + k) * (M * T - T * M) * S v`. -/
theorem ward_identity (hT : ∀ v, T * F v = F v * T) {S : V → A} {v k : V}
    (h1 : Dv F M v * S v = 1) (h2 : S (v + k) * Dv F M (v + k) = 1) :
    S (v + k) * (F k * T) * S v =
      T * S v - S (v + k) * T - S (v + k) * (M * T - T * M) * S v := by
  have hk : F k = Dv F M (v + k) - Dv F M v := by
    unfold Dv; rw [map_add]; abel
  have hc := Dv_mul_comm (M := M) hT v
  rw [hk]
  generalize Dv F M (v + k) = D' at *
  generalize Dv F M v = D at *
  generalize S (v + k) = S' at *
  generalize S v = S0 at *
  have e : S' * ((D' - D) * T) * S0 = (S' * D') * T * S0 - S' * (D * T) * S0 := by
    noncomm_ring
  rw [e, h2, one_mul, hc]
  have e3 : S' * (T * D + (M * T - T * M)) * S0 = S' * T * (D * S0) + S' * (M * T - T * M) * S0 := by
    noncomm_ring
  rw [e3, h1]
  noncomm_ring

/-- S8 and S12 (iv), telescoping form: if `T` commutes with `M` (and with every frame flip) then
`S (v + k) * (F k * T) * S v = T * S v - S (v + k) * T`. -/
theorem ward_telescoping (hT : ∀ v, T * F v = F v * T) (hM : M * T = T * M) {S : V → A} {v k : V}
    (h1 : Dv F M v * S v = 1) (h2 : S (v + k) * Dv F M (v + k) = 1) :
    S (v + k) * (F k * T) * S v = T * S v - S (v + k) * T := by
  rw [ward_identity hT h1 h2, hM]
  simp

/-- With `T = 1` the telescoping form is the identity of `MarkovScattering.SevenPortLine`:
`S (v + k) * F k * S v = S v - S (v + k)`. -/
theorem ward_telescoping_one {S : V → A} {v k : V}
    (h1 : Dv F M v * S v = 1) (h2 : S (v + k) * Dv F M (v + k) = 1) :
    S (v + k) * F k * S v = S v - S (v + k) := by
  have := ward_telescoping (F := F) (M := M) (T := 1) (by simp) (by simp) h1 h2
  simpa using this

/-- S12 (iv) implies (i): the converse that holds. If the telescoping form holds for one pair
`v, k`, with `Dv v` and `Dv (v + k)` invertible (two-sided inverses `S v`, `S (v + k)`), then
`M * T = T * M`. -/
theorem commute_of_telescoping (hT : ∀ v, T * F v = F v * T) {S : V → A} {v k : V}
    (h1 : Dv F M v * S v = 1) (h1' : S v * Dv F M v = 1)
    (h2 : S (v + k) * Dv F M (v + k) = 1) (h2' : Dv F M (v + k) * S (v + k) = 1)
    (h : S (v + k) * (F k * T) * S v = T * S v - S (v + k) * T) :
    M * T = T * M := by
  have := ward_identity hT h1 h2
  rw [h] at this
  have h0 : S (v + k) * (M * T - T * M) * S v = 0 := by
    have := congrArg (fun x => T * S v - S (v + k) * T - x) this
    simpa using this.symm
  have := congrArg (fun x => Dv F M (v + k) * x * Dv F M v) h0
  simp only [mul_zero, zero_mul] at this
  have e : Dv F M (v + k) * (S (v + k) * (M * T - T * M) * S v) * Dv F M v
      = (Dv F M (v + k) * S (v + k)) * (M * T - T * M) * (S v * Dv F M v) := by
    noncomm_ring
  rw [e, h2', h1'] at this
  simpa [sub_eq_zero] using this

end Abstract

/-! ### Part B: readings and port flips -/

section Readings

open MarkovScattering.SevenPortClifford

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The reading `r`: multiplication of a function of the sign vector by `r`. -/
def reading (r : (Fin n → Bool) → R) : Module.End R ((Fin n → Bool) → R) where
  toFun f := fun x => r x * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

lemma reading_apply (r : (Fin n → Bool) → R) (f : (Fin n → Bool) → R) (x : Fin n → Bool) :
    reading r f x = r x * f x := rfl

/-- `r` does not depend on port `A`. -/
def IndepPort (r : (Fin n → Bool) → R) (A : Fin n) : Prop :=
  ∀ (x : Fin n → Bool) (b : Bool), r (Function.update x A b) = r x

/-- S12 (i): a reading that does not depend on port `A` commutes with `raise A`. -/
lemma reading_raise_of_indep {r : (Fin n → Bool) → R} {A : Fin n} (h : IndepPort r A) :
    reading r * raise A = raise A * reading r := by
  ext f y
  by_cases hy : y A = true
  · simp [reading_apply, raise_apply, hy, h y false, mul_left_comm]
  · simp [reading_apply, raise_apply, hy]

/-- S12 (i): a reading that does not depend on port `A` commutes with `lower A`. -/
lemma reading_lower_of_indep {r : (Fin n → Bool) → R} {A : Fin n} (h : IndepPort r A) :
    reading r * lower A = lower A * reading r := by
  ext f y
  by_cases hy : y A = false
  · simp [reading_apply, lower_apply, hy, h y true, mul_left_comm]
  · simp [reading_apply, lower_apply, hy]

lemma sgn_isUnit (y : Fin n → Bool) (A : Fin n) : IsUnit (sgn R y A) :=
  isUnit_of_mul_eq_one _ _ (sgn_mul_self y A)

/-- Criterion for readings (S12, S8 reading): a reading commutes with `raise A + c • lower A`,
for a unit `c`, if and only if it does not depend on port `A`. Taking `c = 1` or `c = -1` gives
the sum and the difference of the flips of port `A`. -/
theorem reading_commute_iff {r : (Fin n → Bool) → R} {A : Fin n} {c : R} (hc : IsUnit c) :
    reading r * (raise A + c • lower A) = (raise A + c • lower A) * reading r ↔ IndepPort r A := by
  constructor
  · intro h x b
    have key : ∀ (y : Fin n → Bool) (f : (Fin n → Bool) → R),
        r y * ((if y A = true then sgn R y A * f (Function.update y A false) else 0) +
          c * (if y A = false then sgn R y A * f (Function.update y A true) else 0)) =
        ((if y A = true then sgn R y A * (r (Function.update y A false) *
            f (Function.update y A false)) else 0) +
          c * (if y A = false then sgn R y A * (r (Function.update y A true) *
            f (Function.update y A true)) else 0)) := by
      intro y f
      have := congrFun (LinearMap.congr_fun h f) y
      simpa [reading_apply, raise_apply, lower_apply] using this
    have hP : ∀ y : Fin n → Bool, y A = true → r y = r (Function.update y A false) := by
      intro y hy
      have := key y (fun z => if z = Function.update y A false then 1 else 0)
      simp [hy] at this
      exact (sgn_isUnit y A).mul_left_cancel (by linear_combination this)
    have hL : ∀ y : Fin n → Bool, y A = false → r y = r (Function.update y A true) := by
      intro y hy
      have := key y (fun z => if z = Function.update y A true then 1 else 0)
      simp [hy] at this
      exact (hc.mul (sgn_isUnit y A)).mul_left_cancel (by linear_combination this)
    cases hx : x A <;> cases b
    · rw [Function.update_eq_self_iff.2 hx.symm]
    · exact (hL x hx).symm
    · exact (hP x hx).symm
    · rw [Function.update_eq_self_iff.2 hx.symm]
  · intro h
    have e1 := reading_raise_of_indep h
    have e2 := reading_lower_of_indep h
    rw [mul_add, add_mul, e1, mul_smul_comm, smul_mul_assoc, e2]

/-- Criterion, sum: a reading commutes with `raise A + lower A` iff it does not depend on port
`A`. -/
theorem reading_commute_add_iff {r : (Fin n → Bool) → R} {A : Fin n} :
    reading r * (raise A + lower A) = (raise A + lower A) * reading r ↔ IndepPort r A := by
  simpa using reading_commute_iff (r := r) (A := A) (c := 1) isUnit_one

/-- Criterion, difference: a reading commutes with `raise A - lower A` iff it does not depend on
port `A`. -/
theorem reading_commute_sub_iff {r : (Fin n → Bool) → R} {A : Fin n} :
    reading r * (raise A - lower A) = (raise A - lower A) * reading r ↔ IndepPort r A := by
  have := reading_commute_iff (r := r) (A := A) (c := -1) (isUnit_one.neg)
  have e : (raise A : Module.End R ((Fin n → Bool) → R)) + (-1 : R) • lower A =
      raise A - lower A := by
    module
  rwa [e] at this

/-- S12 (i), the flips of a port the reading does not depend on: the reading commutes with
`term vp vm A`, for every amplitude. -/
theorem reading_commute_term {r : (Fin n → Bool) → R} {A : Fin n} (h : IndepPort r A)
    (vp vm : Fin n → R) : reading r * term vp vm A = term vp vm A * reading r := by
  unfold term
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    reading_raise_of_indep h, reading_lower_of_indep h]

/-- S12 (i): a reading commutes with `D vp vm` whenever every port carrying a nonzero amplitude
is a port the reading does not depend on. -/
theorem reading_commute_D {r : (Fin n → Bool) → R} (vp vm : Fin n → R)
    (h : ∀ A, (vp A ≠ 0 ∨ vm A ≠ 0) → IndepPort r A) :
    reading r * D vp vm = D vp vm * reading r := by
  unfold D
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : vp A = 0 ∧ vm A = 0
  · simp [term, hA.1, hA.2]
  · exact reading_commute_term (h A (by tauto)) vp vm

end Readings

end MarkovScattering.SevenPortWard
