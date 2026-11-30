import MarkovScattering.ParticleInternalAlgebra

/-!
On six preparations there are two pairs of updates with the same count
of returns on every pair-word. The altered updates fail the mixed
overlapping triple test.
-/

namespace MarkovScattering.ParticleInternalAlgebra

variable {U : Type*}

def runWord (p q : U → U) : List Bool → U → U
  | [], x => x
  | symbol :: rest, x => if symbol then q (runWord p q rest x) else p (runWord p q rest x)

private def parity : List Bool → Bool × Bool
  | [] => (false, false)
  | symbol :: rest =>
    let tail := parity rest
    if symbol then (tail.1, !tail.2) else (!tail.1, tail.2)

private def normal (p q : U → U) (flags : Bool × Bool) (x : U) : U :=
  let mid := if flags.2 then q x else x
  if flags.1 then p mid else mid

private theorem word_normalizes (p q : U → U)
    (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x)
    (comm : ∀ x, q (p x) = p (q x)) (word : List Bool) (x : U) :
    runWord p q word x = normal p q (parity word) x := by
  induction word with
  | nil => rfl
  | cons symbol rest ih =>
    cases hpar : parity rest with
    | mk a b =>
      rw [hpar] at ih
      cases symbol <;> cases a <;> cases b <;>
        simp [runWord, parity, normal, hpar, ih, hp, hq, comm]

abbrev Six := Fin 6

private def combine (x y : Six) : Six :=
  ⟨(3 * (x.val / 3) + y.val % 3) % 6, Nat.mod_lt _ (by decide)⟩

def sixLeft (xy : Pair Six) : Pair Six :=
  (combine xy.2 xy.1, combine xy.1 xy.2)

def sixRight (xy : Pair Six) : Pair Six :=
  (combine xy.1 xy.2, combine xy.2 xy.1)

private def swappedAt (xy : Pair Six) : Prop :=
  xy = (0, 1) ∨ xy = (1, 0) ∨ xy = (0, 3) ∨ xy = (3, 0)

private instance (xy : Pair Six) : Decidable (swappedAt xy) :=
  inferInstanceAs (Decidable (xy = (0, 1) ∨ xy = (1, 0) ∨ xy = (0, 3) ∨ xy = (3, 0)))

def alteredLeft (xy : Pair Six) : Pair Six :=
  if swappedAt xy then sixRight xy else sixLeft xy

def alteredRight (xy : Pair Six) : Pair Six :=
  if swappedAt xy then sixLeft xy else sixRight xy

theorem original_pair_algebra : ∀ xy : Pair Six,
    sixLeft (sixLeft xy) = xy ∧ sixRight (sixRight xy) = xy ∧
      sixLeft (sixRight xy) = xy.swap ∧ sixRight (sixLeft xy) = xy.swap := by
  decide

theorem altered_pair_algebra : ∀ xy : Pair Six,
    alteredLeft (alteredLeft xy) = xy ∧ alteredRight (alteredRight xy) = xy ∧
      alteredLeft (alteredRight xy) = xy.swap ∧ alteredRight (alteredLeft xy) = xy.swap := by
  decide

theorem altered_fixes_diagonal : ∀ x : Six, alteredLeft (x, x) = (x, x) := by
  decide

private theorem fixed_counts_form : ∀ flags : Bool × Bool,
    returnCount (normal sixLeft sixRight flags) = returnCount (normal alteredLeft alteredRight flags) := by
  decide

/-- The pair-word return experiment is identical on the original and
altered updates for every word length and every choice of updates. -/
theorem all_pair_word_returns_agree (word : List Bool) :
    returnCount (runWord sixLeft sixRight word) = returnCount (runWord alteredLeft alteredRight word) := by
  have h₁ := word_normalizes sixLeft sixRight
    (fun x => (original_pair_algebra x).1) (fun x => (original_pair_algebra x).2.1)
    (fun x => (original_pair_algebra x).2.2.2.trans (original_pair_algebra x).2.2.1.symm) word
  have h₂ := word_normalizes alteredLeft alteredRight
    (fun x => (altered_pair_algebra x).1) (fun x => (altered_pair_algebra x).2.1)
    (fun x => (altered_pair_algebra x).2.2.2.trans (altered_pair_algebra x).2.2.1.symm) word
  rw [funext h₁, funext h₂, fixed_counts_form]

theorem six_return_counts :
    returnCount sixLeft = 18 ∧ returnCount sixRight = 12 ∧
      returnCount alteredLeft = 18 ∧ returnCount alteredRight = 12 := by
  decide

set_option maxRecDepth 4000 in
theorem original_overlap : ∀ xyz : Triple Six,
    on12 sixLeft (on23 sixRight xyz) = on23 sixRight (on12 sixLeft xyz) := by
  decide

/-- The mixed triple experiment distinguishes the altered updates. -/
theorem altered_overlap_endpoints :
    on12 alteredLeft (on23 alteredRight (0, 1, 3)) = (0, 0, 4) ∧
      on23 alteredRight (on12 alteredLeft (0, 1, 3)) = (1, 3, 0) := by
  decide

theorem altered_overlap_fails :
    ¬ ∀ xyz : Triple Six, on12 alteredLeft (on23 alteredRight xyz) =
      on23 alteredRight (on12 alteredLeft xyz) := by
  intro h
  exact (by decide : ((0, 0, 4) : Triple Six) ≠ (1, 3, 0)) <|
    altered_overlap_endpoints.1.symm.trans ((h (0, 1, 3)).trans altered_overlap_endpoints.2)

theorem altered_has_no_product_frame {A B : Type*} :
    ¬ ∃ frame : Six ≃ A × B,
      (∀ x y, (frame ((alteredLeft (x, y)).1), frame ((alteredLeft (x, y)).2)) =
        swapLeft (frame x) (frame y)) ∧
      (∀ x y, (frame ((alteredRight (x, y)).1), frame ((alteredRight (x, y)).2)) =
        swapRight (frame x) (frame y)) := by
  rintro ⟨e, h₁, h₂⟩
  exact altered_overlap_fails (overlap_of_product_frame e h₁ h₂)

private def rotatePair (xy : Pair (Fin 3)) : Pair (Fin 3) :=
  if xy.1 = xy.2 then xy else (xy.1 + 1, xy.2 + 1)

private def inverseRotateAndSwap (xy : Pair (Fin 3)) : Pair (Fin 3) :=
  if xy.1 = xy.2 then xy else (xy.2 + 2, xy.1 + 2)

/-- Full exchange in either pair composition order and fixed equal inputs
do not by themselves make each update involutive. -/
theorem pair_equations_do_not_force_involution :
    ∃ p q : Pair (Fin 3) → Pair (Fin 3),
      (∀ z, p (q z) = z.swap) ∧ (∀ z, q (p z) = z.swap) ∧
      (∀ x, p (x, x) = (x, x)) ∧ ¬ Function.Involutive p := by
  refine ⟨rotatePair, inverseRotateAndSwap, by decide, by decide, by decide, ?_⟩
  intro hp
  exact (by decide : rotatePair (rotatePair (0, 1)) ≠ (0, 1)) (hp (0, 1))

end MarkovScattering.ParticleInternalAlgebra
