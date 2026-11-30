import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The oriented volume and the normal-first facet coordinate change -/

namespace MarkovScattering.WordCanonicalForm

open Matrix
open scoped BigOperators

noncomputable section

abbrev TopForm (ι : Type*) := AlternatingMap ℝ (ι → ℝ) ℝ ι

def coordinateVolume (ι : Type*) [Fintype ι] [DecidableEq ι] : TopForm ι :=
  Matrix.detRowAlternating

/-- Rows are argument vectors, columns are the oriented coordinates. -/
theorem coordinateVolume_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ι → ℝ) : coordinateVolume ι v = Matrix.det v := rfl

/-- The usual determinant Jacobian law for pullback of a top alternating form. -/
theorem coordinateVolume_pullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (coordinateVolume ι).compLinearMap A.vecMulLinear =
      A.det • coordinateVolume ι := by
  ext v
  change (Matrix.det (Matrix.of v * A) : ℝ) = A.det * Matrix.det v
  rw [Matrix.det_mul, mul_comm]
  rfl

abbrev FacetCoordinates (I O : Type*) := I ⊕ O
abbrev ParentCoordinates (I O : Type*) := Unit ⊕ FacetCoordinates I O

/-- In normal-first order, the parent coordinate of the inner anchor is
r minus the sum of inner free coordinates. The other free coordinates
are unchanged. Translations do not affect this Jacobian. -/
def facetShear (I O : Type*) [DecidableEq I] [DecidableEq O] :
    Matrix (ParentCoordinates I O) (ParentCoordinates I O) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0
    (fun i _ => match i with | Sum.inl _ => -1 | Sum.inr _ => 0) 1

theorem facetShear_det (I O : Type*) [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] :
    (facetShear I O).det = 1 := by
  unfold facetShear
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]

/-- The facet coordinate shear preserves the oriented parent volume. -/
theorem facetShear_preserves_volume (I O : Type*) [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] :
    (coordinateVolume (ParentCoordinates I O)).compLinearMap (facetShear I O).vecMulLinear =
      coordinateVolume (ParentCoordinates I O) := by
  rw [coordinateVolume_pullback, facetShear_det, one_smul]

theorem facetShear_apply_normal {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (x : ParentCoordinates I O → ℝ) :
    ((facetShear I O).vecMulLinear x) (Sum.inl ()) =
      x (Sum.inl ()) - ∑ i : I, x (Sum.inr (Sum.inl i)) := by
  change ∑ j, x j * facetShear I O j (Sum.inl ()) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [facetShear, Matrix.fromBlocks, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem facetShear_apply_tangent {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (x : ParentCoordinates I O → ℝ)
    (i : FacetCoordinates I O) :
    ((facetShear I O).vecMulLinear x) (Sum.inr i) = x (Sum.inr i) := by
  change ∑ j, x j * facetShear I O j (Sum.inr i) = _
  rw [Fintype.sum_sum_type]
  simp [facetShear, Matrix.fromBlocks, Matrix.one_apply]

/-- Insert the unit normal with zero tangent coordinates before a facet frame. -/
def normalFirstFrame {I O : Type*} (v : FacetCoordinates I O → FacetCoordinates I O → ℝ) :
    ParentCoordinates I O → ParentCoordinates I O → ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 v

/-- Contracting with the unit normal leaves the oriented facet top form. -/
theorem coordinateVolume_normalFirst {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (v : FacetCoordinates I O → FacetCoordinates I O → ℝ) :
    coordinateVolume (ParentCoordinates I O) (normalFirstFrame v) =
      coordinateVolume (FacetCoordinates I O) v := by
  simp only [coordinateVolume_apply, normalFirstFrame, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul]

/-- A frame supported separately on the two lower factors. -/
def productFrame {I O : Type*} (u : I → I → ℝ) (v : O → O → ℝ) :
    FacetCoordinates I O → FacetCoordinates I O → ℝ :=
  Matrix.fromBlocks u 0 0 v

theorem coordinateVolume_product {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (u : I → I → ℝ) (v : O → O → ℝ) :
    coordinateVolume (FacetCoordinates I O) (productFrame u v) =
      coordinateVolume I u * coordinateVolume O v := by
  simp only [coordinateVolume_apply, productFrame, Matrix.det_fromBlocks_zero₂₁]

/-- Wedge of scalar top forms in the ordered product coordinates. Its
evaluation on separate frames is precisely the product with inner first. -/
def productTopForm {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (a b : ℝ) : TopForm (FacetCoordinates I O) :=
  (a * b) • coordinateVolume (FacetCoordinates I O)

theorem productTopForm_apply {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (a b : ℝ) (u : I → I → ℝ) (v : O → O → ℝ) :
    productTopForm a b (productFrame u v) =
      (a • coordinateVolume I) u * (b • coordinateVolume O) v := by
  simp only [productTopForm, AlternatingMap.smul_apply, smul_eq_mul, coordinateVolume_product]
  ring

end
end MarkovScattering.WordCanonicalForm
