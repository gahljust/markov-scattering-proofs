import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! A local lift of each of three conserved observations exists exactly when
the observation homomorphism has an additive section. -/

namespace MarkovScattering.ConservedObservationLift

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

/-- Three local lifts that preserve every zero-sum triple give an additive section.
Its underlying function is the first lift with its value at zero subtracted. -/
theorem section_of_conserved_lifts (π : B →+ C) (f g h : C → B)
    (hf : ∀ x, π (f x) = x)
    (conserve : ∀ x y z, x + y + z = 0 → f x + g y + h z = 0) :
    ∃ s : C →+ B, π.comp s = AddMonoidHom.id C := by
  have combine (x y : C) : f (x + y) + g 0 = f x + g y := by
    apply add_right_cancel (b := h (-(x + y)))
    have hsum : x + y + -(x + y) = 0 := add_neg_cancel (x + y)
    rw [conserve (x + y) 0 (-(x + y)) (by simpa only [add_zero] using hsum),
      conserve x y (-(x + y)) hsum]
  have compare (y : C) : f y + g 0 = f 0 + g y := by
    simpa only [zero_add] using combine 0 y
  let s : C →+ B :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self (f 0)
      map_add' := fun x y => by
        calc
          f (x + y) - f 0 = (f (x + y) + g 0) - (f 0 + g 0) := by abel
          _ = (f x - f 0) + ((f 0 + g y) - (f 0 + g 0)) := by rw [combine]; abel
          _ = (f x - f 0) + (f y - f 0) := by rw [← compare]; abel }
  refine ⟨s, ?_⟩
  ext x
  change π (f x - f 0) = x
  rw [map_sub, hf, hf, sub_zero]

/-- An additive section provides three local lifts by using the same map at
each site. -/
theorem conserved_lifts_of_section (π : B →+ C) (s : C →+ B)
    (section_eq : π.comp s = AddMonoidHom.id C) :
    ∃ f g h : C → B,
      (∀ x, π (f x) = x) ∧ (∀ x, π (g x) = x) ∧ (∀ x, π (h x) = x) ∧
      (∀ x y z, x + y + z = 0 → f x + g y + h z = 0) := by
  have lift (x : C) : π (s x) = x := DFunLike.congr_fun section_eq x
  refine ⟨s, s, s, lift, lift, lift, ?_⟩
  intro x y z hsum
  rw [← map_add, ← map_add, hsum, map_zero]

/-- Local conserving lifts exist precisely for a split observation map. -/
theorem conserved_lifts_iff_section (π : B →+ C) :
    (∃ f g h : C → B,
      (∀ x, π (f x) = x) ∧ (∀ x, π (g x) = x) ∧ (∀ x, π (h x) = x) ∧
      (∀ x y z, x + y + z = 0 → f x + g y + h z = 0)) ↔
    (∃ s : C →+ B, π.comp s = AddMonoidHom.id C) := by
  constructor
  · rintro ⟨f, g, h, hf, _, _, conserve⟩
    exact section_of_conserved_lifts π f g h hf conserve
  · rintro ⟨s, section_eq⟩
    exact conserved_lifts_of_section π s section_eq

/-- Reduction modulo two has no additive section from modulo four. -/
theorem modFourToTwo_no_section :
    ¬ ∃ s : ZMod 2 →+ ZMod 4,
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.comp s =
        AddMonoidHom.id (ZMod 2) := by
  rintro ⟨s, section_eq⟩
  have horder : s 1 + s 1 = 0 := by
    rw [← map_add, show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
  have hcast : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (s 1) = 1 :=
    DFunLike.congr_fun section_eq (1 : ZMod 2)
  have incompatible : ∀ b : ZMod 4, b + b = 0 →
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b ≠ 1 := by decide
  exact incompatible (s 1) horder hcast

end MarkovScattering.ConservedObservationLift
