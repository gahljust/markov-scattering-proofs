import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A discrete lift-sensitive rotation observer. Q8 covers the Klein group
of diagonal half turns in three dimensions. A coherent reference distinguishes
the two lifts, whereas rotation labels and unsigned spinor readouts do not.
This supplies a finite spin reference model, without assigning spin to the
particle dictionary or constructing the continuous Lorentz little group. -/

namespace MarkovScattering.ParticleFamily.LittleGroup

open scoped BigOperators
open QuaternionGroup

abbrev Q := QuaternionGroup 2

abbrev V := ZMod 2 × ZMod 2

/-- The nontrivial central lift of the identity rotation. -/
def central : Q := a 2

def rotation : Q → V
  | a i => (i.val, 0)
  | xa i => (i.val, 1)

theorem rotation_mul : ∀ q r : Q, rotation (q*r) = rotation q + rotation r := by decide

def cover : Q →* Multiplicative V where
  toFun q := Multiplicative.ofAdd (rotation q)
  map_one' := rfl
  map_mul' := rotation_mul

theorem rotation_surjective : Function.Surjective rotation := by
  change ∀ x : V, ∃ q : Q, rotation q = x
  decide

theorem central_sq : central * central = 1 := by decide

theorem central_nontrivial : central ≠ 1 := by decide

theorem central_commutes : ∀ q : Q, central*q = q*central := by decide

/-- Each physical rotation has exactly two lifts related by the center. -/
theorem lifts : ∀ q r : Q, rotation q = rotation r ↔ r = q ∨ r = central*q := by decide

theorem central_changes_lift (q : Q) : central*q ≠ q := by
  intro h
  exact central_nontrivial (mul_right_cancel (h.trans (one_mul q).symm))

private abbrev U := Matrix (Fin 2) (Fin 2) GaussianInt

private def imUnit : GaussianInt := ⟨0,1⟩

private def aMatrix (t : ZMod 4) : U :=
  (![1, !![imUnit,0;0,-imUnit], -1, -!![imUnit,0;0,-imUnit]] : Fin 4 → U) ⟨t.val,t.val_lt⟩

private def xMatrix : U := !![0,1;-1,0]

private def rawSpin : Q → U
  | a i => aMatrix i
  | xa i => xMatrix * aMatrix i

private theorem raw_mul : ∀ q r : Q, rawSpin (q*r) = rawSpin q * rawSpin r := by decide

private theorem raw_one : rawSpin 1 = 1 := by decide

private def rawRep : Q →* U where
  toFun := rawSpin
  map_one' := raw_one
  map_mul' := raw_mul

/-- The usual two-dimensional complex spin representation of Q8. -/
def spin : Q →* Matrix (Fin 2) (Fin 2) ℂ :=
  GaussianInt.toComplex.mapMatrix.toMonoidHom.comp rawRep

private theorem raw_central : rawSpin central = -1 := by decide

@[simp] theorem spin_central : spin central = -1 := by
  change GaussianInt.toComplex.mapMatrix (rawSpin central) = -1
  rw [raw_central, map_neg, map_one]

theorem spin_changes_sign (q : Q) : spin (central*q) = - spin q := by
  rw [map_mul, spin_central, neg_mul, one_mul]

private theorem raw_unitary : ∀ q : Q, rawSpin q * star (rawSpin q) = 1 := by decide

private theorem gaussian_star (z : GaussianInt) :
    GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := by
  rw [GaussianInt.toComplex_def₂ (star z), GaussianInt.toComplex_def₂ z]
  apply Complex.ext
  · exact congrArg (fun k : ℤ => (k : ℝ)) (Zsqrtd.re_star z)
  · rw [Zsqrtd.im_star]
    exact Int.cast_neg _

theorem spin_isUnitary (q : Q) :
    spin q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h : GaussianInt.toComplex.mapMatrix (star (rawSpin q)) = star (spin q) := by
    ext i j
    exact gaussian_star _
  rw [← h]
  change GaussianInt.toComplex.mapMatrix (rawSpin q) *
    GaussianInt.toComplex.mapMatrix (star (rawSpin q)) = 1
  rw [← map_mul, raw_unitary, map_one]

/-- Physical-vector reading as a three-axis diagonal half turn, with the
three nontrivial signs of the Klein group. -/
def vectorAxes (q : Q) : Fin 3 → ℤ :=
  let s := fun t : ZMod 2 => if t=0 then (1 : ℤ) else -1
  ![s (rotation q).1, s (rotation q).2, s ((rotation q).1 + (rotation q).2)]

/-- These three diagonal signs compose as proper spatial rotations. -/
theorem vector_compose :
    ∀ (q r : Q) (i : Fin 3), vectorAxes (q*r) i = vectorAxes q i * vectorAxes r i := by
  decide

theorem vector_orientation :
    ∀ q : Q, vectorAxes q 0 * vectorAxes q 1 * vectorAxes q 2 = 1 := by decide

theorem vector_central : vectorAxes central = (fun _ => 1) := by decide

theorem vector_same_of_same_rotation {q r : Q} (h : rotation q = rotation r) :
    vectorAxes q = vectorAxes r := by simp [vectorAxes,h]

/-- Compare to a calibrated spin reference in the same basis. This is a real
signed matrix coefficient of the relative unitary. -/
def referenceRead (ref q : Q) : ℝ := (spin (ref⁻¹*q) 0 0).re

theorem reference_self (q : Q) : referenceRead q q = 1 := by
  simp [referenceRead]

theorem reference_other_lift (q : Q) : referenceRead q (central*q) = -1 := by
  have h : q⁻¹ * (central*q) = central := by
    rw [central_commutes q, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [referenceRead, h, spin_central]
  simp

theorem reference_separates_lifts {q r : Q} (h : rotation q = rotation r) :
    referenceRead q r = 1 ↔ q = r := by
  rcases (lifts q r).1 h with rfl | rfl
  · simp [reference_self]
  · rw [reference_other_lift]
    constructor
    · norm_num
    · intro hh
      exact (central_changes_lift q hh.symm).elim

/-- Tensor-product coefficients are products of the coefficients of each
factor. The simultaneous central lift acts by (-1)^n on n spinor factors. -/
def tensorCoefficient {n : ℕ} (qs : Fin n → Q) (i j : Fin n → Fin 2) : ℂ :=
  ∏ k, spin (qs k) (i k) (j k)

theorem tensor_central_sign {n : ℕ} (qs : Fin n → Q) (i j : Fin n → Fin 2) :
    tensorCoefficient (fun k => central * qs k) i j =
      (-1 : ℂ)^n * tensorCoefficient qs i j := by
  unfold tensorCoefficient
  calc
    _ = ∏ k, (-1 : ℂ) * spin (qs k) (i k) (j k) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [spin_changes_sign, Matrix.neg_apply, neg_one_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The two-factor Kronecker representation respects the composition of
independently supplied lifts. -/
def tensorSpin : Q × Q →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun q := Matrix.kronecker (spin q.1) (spin q.2)
  map_one' := by
    change Matrix.kronecker (spin 1) (spin 1) = 1
    rw [map_one]
    exact Matrix.one_kronecker_one
  map_mul' q r := by
    change Matrix.kronecker (spin (q.1*r.1)) (spin (q.2*r.2)) = _
    rw [map_mul, map_mul]
    exact Matrix.mul_kronecker_mul _ _ _ _

theorem tensorSpin_centralPair : tensorSpin (central,central) = 1 := by
  change Matrix.kronecker (spin central) (spin central) = 1
  rw [spin_central, ← Matrix.one_kronecker_one (m := Fin 2) (n := Fin 2)]
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  change ((-1 : Matrix (Fin 2) (Fin 2) ℂ) i₁ j₁) *
    ((-1 : Matrix (Fin 2) (Fin 2) ℂ) i₂ j₂) = _
  simp only [Matrix.neg_apply, neg_mul_neg]
  rfl

/-- A detector which squares the magnitude has the same reading on both lifts. -/
theorem unsigned_matrix_read_alias {q r : Q} (h : rotation q = rotation r)
    (i j : Fin 2) : Complex.normSq (spin q i j) = Complex.normSq (spin r i j) := by
  rcases (lifts q r).1 h with rfl | rfl
  · rfl
  · simp [spin_changes_sign]

/-- A path of rotation observations after a supplied list of increments. -/
def rotationHistory (q : Q) (increments : List Q) : List V :=
  (increments.scanl (fun s g => s*g) q).map rotation

/-- All rotation histories alias. The statement is pointwise in the increment
list, so also holds for arbitrary shared positive mixtures on those lists. -/
theorem rotation_history_alias {q r : Q} (h : rotation q = rotation r) (increments : List Q) :
    rotationHistory q increments = rotationHistory r increments := by
  induction increments generalizing q r with
  | nil => simp [rotationHistory,h]
  | cons a as ih =>
    simp only [rotationHistory, List.scanl_cons]
    exact congrArg₂ List.cons h (ih (rotation_mul q a ▸ rotation_mul r a ▸ congrArg (· + rotation a) h))


/-- A unit-probability jump applies one calibrated spin lift on the right. -/
def jumpKernel (g q r : Q) : ℝ := if q*g = r then 1 else 0

theorem jumpKernel_nonneg (g q r : Q) : 0 ≤ jumpKernel g q r := by
  unfold jumpKernel
  split <;> norm_num

theorem jumpKernel_row_sum (g q : Q) : ∑ r, jumpKernel g q r = 1 := by
  simp [jumpKernel]

/-- Two successive deterministic half turns return to the identical physical
orientation but reverse the coherent spin-reference reading. -/
theorem two_half_turns (q : Q) :
    let g : Q := a 1
    let r := (q*g)*g
    jumpKernel g q (q*g) = 1 ∧ jumpKernel g (q*g) r = 1 ∧
      rotation r = rotation q ∧ referenceRead q r = -1 := by
  dsimp only
  have h : (a 1 : Q) * a 1 = central := by decide
  have he : (q*a 1)*a 1 = central*q := by rw [mul_assoc, h, central_commutes]
  refine ⟨by simp [jumpKernel], by simp [jumpKernel], ?_, ?_⟩
  · rw [he, rotation_mul]
    have hz : rotation central = 0 := by decide
    rw [hz, zero_add]
  · rw [he, reference_other_lift]

end MarkovScattering.ParticleFamily.LittleGroup
