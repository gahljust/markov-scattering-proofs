import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A four-leg mass spectral condition for an additive charge group. It
characterizes diagonals of symmetric biadditive forms, even on groups with
torsion. The charge group is supplied and the squared masses are readings. -/

namespace MarkovScattering.ChargedSpectrum
noncomputable section
variable {G : Type*} [AddCommGroup G]

abbrev Pairing (G : Type*) [AddCommGroup G] := G →+ G →+ ℝ

/-- The three intermediate squared masses add up to the four external
squared masses in every conserved quadruple. -/
def FourPoint (μ : G → ℝ) : Prop :=
  ∀ x y z w, x+y+z+w = 0 → μ (x+y) + μ (x+z) + μ (y+z) = μ x + μ y + μ z + μ w

def polar (μ : G → ℝ) (x y : G) := (μ (x+y)-μ x-μ y)/2

theorem FourPoint.zero {μ : G → ℝ} (h : FourPoint μ) : μ 0 = 0 := by
  have hz := h 0 0 0 0 (by simp)
  simp only [zero_add] at hz
  linarith

theorem FourPoint.even {μ : G → ℝ} (h : FourPoint μ) (x : G) : μ (-x) = μ x := by
  have he := h x 0 0 (-x) (by simp)
  simp only [add_zero, h.zero] at he
  linarith

theorem FourPoint.triple {μ : G → ℝ} (h : FourPoint μ) (x y z : G) :
    μ (x+y+z) + μ x + μ y + μ z = μ (x+y)+μ (x+z)+μ (y+z) := by
  have he := h x y z (-(x+y+z)) (add_neg_cancel _)
  rw [h.even] at he
  linarith

theorem polar_comm (μ : G → ℝ) (x y : G) : polar μ x y = polar μ y x := by
  simp only [polar, add_comm y x]
  ring

theorem FourPoint.polar_add {μ : G → ℝ} (h : FourPoint μ) (x y z : G) :
    polar μ (x+y) z = polar μ x z + polar μ y z := by
  unfold polar
  linarith [h.triple x y z]

def FourPoint.pairing {μ : G → ℝ} (h : FourPoint μ) : Pairing G where
  toFun x := {
    toFun := polar μ x
    map_zero' := by simp [polar,h.zero]
    map_add' := fun y z => by
      rw [polar_comm μ x (y+z),h.polar_add,polar_comm μ y x,polar_comm μ z x] }
  map_zero' := by ext x; simp [polar,h.zero]
  map_add' x y := by ext z; exact h.polar_add x y z

theorem FourPoint.diagonal {μ : G → ℝ} (h : FourPoint μ) (x : G) : h.pairing x x = μ x := by
  have he := (h.pairing x).map_neg x
  change polar μ x (-x) = -(h.pairing x x) at he
  simp only [polar,add_neg_cancel,h.zero,h.even] at he
  linarith

theorem diagonal_fourPoint (B : Pairing G) :
    FourPoint (fun x => B x x) := by
  intro x y z w hw
  have ew : w = -(x+y+z) := eq_neg_of_add_eq_zero_right hw
  subst w
  simp only [map_add,map_neg,AddMonoidHom.add_apply,AddMonoidHom.neg_apply]
  ring

theorem polar_diagonal (B : Pairing G) (hs : ∀ x y, B x y = B y x) (x y : G) :
    polar (fun z => B z z) x y = B x y := by
  simp only [polar,map_add,AddMonoidHom.add_apply,hs y x]
  ring

/-- Every passing mass assignment has exactly one symmetric pairing. If the
mass readings are nonnegative, its diagonal is positive semidefinite. -/
theorem fourPoint_iff_unique_pairing (μ : G → ℝ) :
    FourPoint μ ↔ ∃! B : Pairing G, (∀ x y, B x y = B y x) ∧ ∀ x, B x x = μ x := by
  constructor
  · intro h
    refine ⟨h.pairing,⟨polar_comm μ,h.diagonal⟩,?_⟩
    rintro B ⟨hs,hd⟩
    ext x y
    change B x y = polar μ x y
    rw [← funext hd,polar_diagonal B hs]
  · rintro ⟨B,⟨_,hd⟩,_⟩
    rw [← funext hd]
    exact diagonal_fourPoint B

theorem FourPoint.integer_multiple {μ : G → ℝ} (h : FourPoint μ) (k : ℤ) (x : G) :
    μ (k • x) = (k : ℝ)^2 * μ x := by
  rw [← h.diagonal (k • x)]
  simp only [map_zsmul,AddMonoidHom.zsmul_apply,h.diagonal]
  simp [zsmul_eq_mul, pow_two, mul_assoc]

theorem FourPoint.torsion_mass_zero {μ : G → ℝ} (h : FourPoint μ) {x : G} {k : ℤ}
    (hk : k ≠ 0) (hx : k • x = 0) : μ x = 0 := by
  have he := h.integer_multiple k x
  rw [hx,h.zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hk))

/-- Changing to a quartic charge law keeps the zero and unit-charge masses
and violates the four-leg condition. -/
theorem quartic_fails : ¬ FourPoint (fun k : ℤ => (k : ℝ)^4) := by
  intro h
  have he := h 1 1 (-1) (-1) (by decide)
  norm_num at he

end
end MarkovScattering.ChargedSpectrum
