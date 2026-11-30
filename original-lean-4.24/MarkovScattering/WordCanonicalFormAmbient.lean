import MarkovScattering.WordCanonicalFormCharacterization

/-! # A single ambient orientation for all facet charts -/

namespace MarkovScattering.WordCanonicalForm

open WordGeometry WordPlanarTrees
open Matrix

noncomputable section

variable {m : ℕ}

/-- The same ambient alternating form is used for every chosen facet. -/
def ambientForm (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ) : TopForm (Fin m) :=
  amplitude (slack c y) Finset.univ • coordinateVolume (Fin m)

/-- Insert the unit normal to the total-mass slice in the missing coordinate
slot. Relabel the full frame by the original gap indices. -/
def ambientFrame (A : Anchors m) (v : Parent A → Fin m → ℝ) : Fin m → Fin m → ℝ :=
  fun i => (Sum.elim (fun _ : Unit => Pi.single A.outer 1) v) ((fullIndexEquiv A).symm i)

theorem ambientVolume_eq_sliceVolume (A : Anchors m) (v : Parent A → Fin m → ℝ) :
    coordinateVolume (Fin m) (ambientFrame A v) = sliceVolume A v := by
  rw [coordinateVolume_apply]
  change Matrix.det (ambientFrame A v) = Matrix.det (fun i => project A (v i))
  rw [← Matrix.det_submatrix_equiv_self (fullIndexEquiv A)]
  have hOuter : (fullIndexEquiv A).symm A.outer = Sum.inl () := by
    apply (fullIndexEquiv A).injective
    simp
  let b : Matrix (Parent A) Unit ℝ := fun i _ => v i A.outer
  have e : (Matrix.of (ambientFrame A v)).submatrix (fullIndexEquiv A) (fullIndexEquiv A) =
      Matrix.fromBlocks 1 0 b (Matrix.of (fun i => project A (v i))) := by
    ext i j
    rcases i with (_ | i) <;> rcases j with (_ | j)
    · simp [ambientFrame, Matrix.fromBlocks, hOuter]
    · have hn : fullIndexEquiv A (.inr j) ≠ A.outer := by
        intro h
        exact Sum.inr_ne_inl ((fullIndexEquiv A).injective (h.trans (fullIndexEquiv_outer A ()).symm))
      simp [ambientFrame, Matrix.fromBlocks, hOuter, Pi.single_eq_of_ne hn]
    · simp [ambientFrame, Matrix.fromBlocks, b]
    · rcases j with (_ | j) <;> simp [ambientFrame, Matrix.fromBlocks, project]
  change Matrix.det ((Matrix.of (ambientFrame A v)).submatrix _ _) = _
  rw [e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  rfl

private def withSumColumn {I : Type*} [Fintype I]
    (M : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ) : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ :=
  Matrix.of fun i => Sum.elim (fun _ => ∑ k, M i k) (fun k => M i (.inr k))

private theorem det_column_sum {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ) :
    M.det = (withSumColumn M).det := by
  let U : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ :=
    Matrix.fromBlocks 1 0 (fun _ _ => 1) 1
  have hU : U.det = 1 := by
    simp only [U, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hM : M * U = withSumColumn M := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases j with (_ | j)
    · simp [U, withSumColumn, Matrix.fromBlocks, Fintype.sum_sum_type]
    · simp [U, withSumColumn, Matrix.fromBlocks, Matrix.one_apply]
  rw [← hM, Matrix.det_mul, hU, mul_one]

/-- Insert an arbitrary transverse vector in the missing slot of a frame. -/
def ambientFrameWithNormal (A : Anchors m) (n : Fin m → ℝ) (v : Parent A → Fin m → ℝ) :
    Fin m → Fin m → ℝ := fun i =>
  (Sum.elim (fun _ : Unit => n) v) ((fullIndexEquiv A).symm i)

/-- On a tangent frame the ambient determinant depends on the chosen
transverse vector only through its derivative of total mass. -/
theorem ambientVolume_with_normal (A : Anchors m) (n : Fin m → ℝ) (v : Parent A → Fin m → ℝ)
    (hv : ∀ j, ∑ i, v j i = 0) :
    coordinateVolume (Fin m) (ambientFrameWithNormal A n v) =
      (∑ i, n i) * sliceVolume A v := by
  rw [coordinateVolume_apply]
  change Matrix.det (Matrix.of (ambientFrameWithNormal A n v)) =
    (∑ i, n i) * Matrix.det (Matrix.of (fun i => project A (v i)))
  rw [← Matrix.det_submatrix_equiv_self (fullIndexEquiv A)]
  let N : Matrix (Unit ⊕ Parent A) (Unit ⊕ Parent A) ℝ :=
    (Matrix.of (ambientFrameWithNormal A n v)).submatrix (fullIndexEquiv A) (fullIndexEquiv A)
  change N.det = _
  rw [det_column_sum]
  let W : Matrix Unit (Parent A) ℝ := fun _ => project A n
  have e : withSumColumn N =
      Matrix.fromBlocks (fun _ _ => ∑ i, n i) W 0
        (Matrix.of (fun i => project A (v i))) := by
    ext i j
    rcases i with (_ | i) <;> rcases j with (_ | j)
    · simp [withSumColumn, N, ambientFrameWithNormal, Matrix.fromBlocks, Equiv.sum_comp]
    · rcases j with (_ | j) <;>
        simp [withSumColumn, N, ambientFrameWithNormal, Matrix.fromBlocks, W, project]
    · simp [withSumColumn, N, ambientFrameWithNormal, Matrix.fromBlocks, Equiv.sum_comp, hv i]
    · rcases j with (_ | j) <;>
        simp [withSumColumn, N, ambientFrameWithNormal, Matrix.fromBlocks, project]
  rw [e, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]

def gapPermutation (A B : Anchors m) (e : Parent A ≃ Parent B) : Equiv.Perm (Fin m) :=
  (fullIndexEquiv A).symm.trans (((Equiv.refl Unit).sumCongr e).trans (fullIndexEquiv B))

/-- Reordering the independent slots and moving the eliminated anchor changes
the slice orientation by exactly the sign of the resulting gap permutation. -/
theorem sliceVolume_change_orientation (A B : Anchors m) (e : Parent A ≃ Parent B)
    (v : Parent A → Fin m → ℝ) (hv : ∀ j, ∑ i, v j i = 0) :
    sliceVolume B (fun j => v (e.symm j)) =
      ((Equiv.Perm.sign (gapPermutation A B e).symm : ℤˣ) : ℤ) * sliceVolume A v := by
  let n : Fin m → ℝ := Pi.single A.outer 1
  have hn : ∑ i, n i = 1 := by simp [n]
  have hA := ambientVolume_with_normal A n v hv
  have hB := ambientVolume_with_normal B n (fun j => v (e.symm j)) (fun j => hv (e.symm j))
  rw [hn, one_mul] at hA hB
  rw [← hA, ← hB, coordinateVolume_apply, coordinateVolume_apply]
  let σ := (gapPermutation A B e).symm
  have h : Matrix.of (ambientFrameWithNormal B n (fun j => v (e.symm j))) =
      (Matrix.of (ambientFrameWithNormal A n v)).submatrix σ id := by
    ext i j
    change ambientFrameWithNormal B n (fun j => v (e.symm j)) i j =
      ambientFrameWithNormal A n v (σ i) j
    have hi : (fullIndexEquiv A).symm (σ i) =
        (Equiv.refl Unit).sumCongr e.symm ((fullIndexEquiv B).symm i) := by
      simp [σ, gapPermutation, Equiv.sumCongr_symm]
    simp only [ambientFrameWithNormal, hi]
    rcases (fullIndexEquiv B).symm i with (_ | k) <;> rfl
  change (Matrix.of (ambientFrameWithNormal B n (fun j => v (e.symm j)))).det =
    _ * (Matrix.of (ambientFrameWithNormal A n v)).det
  rw [h, Matrix.det_permute]

/-- The form measured by the word return is the contraction of a common
ambient form, using the gap order for the missing total-normal slot. -/
theorem ambientForm_eq_observationForm (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (A : Anchors m) (y : Fin m → ℝ) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hy : ∑ i, y i = scale c) (hi : InInterior c y) (v : Parent A → Fin m → ℝ) :
    ambientForm c y (ambientFrame A v) = observationForm hm c A y hc hy hi v := by
  rw [observationForm_eq_kinematicForm]
  simp only [ambientForm, kinematicForm, AlternatingMap.smul_apply, ambientVolume_eq_sliceVolume]

end
end MarkovScattering.WordCanonicalForm
