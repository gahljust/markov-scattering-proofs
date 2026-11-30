import MarkovScattering.WordCanonicalFormInfinity
import MarkovScattering.WordCanonicalFormLowerReturns
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Reciprocal-coordinate Jacobian and the generic infinity limit -/

namespace MarkovScattering.WordCanonicalForm

open WordGeometry WordPlanarTrees WordCanonicalUniqueness Matrix Filter
open scoped BigOperators Topology

noncomputable section

variable {m : ℕ}

/-- The affine chart at a projective direction whose first coordinate is nonzero. -/
def reciprocalCoordinates {I : Type*} (u : I → ℝ) (t : ℝ) : Unit ⊕ I → ℝ
  | .inl _ => t⁻¹
  | .inr i => t⁻¹ * u i

/-- Rows are coordinate directions in the source, columns in the target. -/
def reciprocalJacobian {I : Type*} [DecidableEq I] (u : I → ℝ) (t : ℝ) :
    Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ :=
  Matrix.fromBlocks ((-(t ^ 2)⁻¹) • (1 : Matrix Unit Unit ℝ))
    (fun _ i => (-(t ^ 2)⁻¹) * u i) 0
    (t⁻¹ • (1 : Matrix I I ℝ))

theorem reciprocalJacobian_normal_derivative {I : Type*} [DecidableEq I]
    (u : I → ℝ) {t : ℝ} (ht : t ≠ 0) (j : Unit ⊕ I) :
    HasDerivAt (fun s => reciprocalCoordinates u s j) (reciprocalJacobian u t (.inl ()) j) t := by
  rcases j with (_ | j)
  · simpa [reciprocalCoordinates, reciprocalJacobian, Matrix.fromBlocks] using hasDerivAt_inv ht
  · simpa only [reciprocalCoordinates, reciprocalJacobian, Matrix.fromBlocks] using
      (hasDerivAt_inv ht).mul_const (u j)

theorem reciprocalJacobian_tangent_derivative {I : Type*} [DecidableEq I]
    (u : I → ℝ) (t : ℝ) (i : I) (j : Unit ⊕ I) :
    HasDerivAt (fun s : ℝ => reciprocalCoordinates (u + s • (Pi.single i 1 : I → ℝ)) t j)
      (reciprocalJacobian u t (.inr i) j) 0 := by
  rcases j with (_ | j)
  · simpa [reciprocalCoordinates, reciprocalJacobian, Matrix.fromBlocks] using
      hasDerivAt_const (0 : ℝ) (t⁻¹)
  · have h := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i 1 : I → ℝ) j)).const_add (u j)
    by_cases hij : i = j
    · subst j
      simpa [reciprocalCoordinates, reciprocalJacobian, Matrix.fromBlocks] using HasDerivAt.const_mul (t⁻¹) h
    · simpa [reciprocalCoordinates, reciprocalJacobian, Matrix.fromBlocks, Matrix.one_apply,
        Pi.single_eq_of_ne (Ne.symm hij), hij] using HasDerivAt.const_mul (t⁻¹) h

theorem reciprocalJacobian_det {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → ℝ) (t : ℝ) :
    (reciprocalJacobian u t).det = -(t ^ (Fintype.card (Unit ⊕ I) + 1))⁻¹ := by
  unfold reciprocalJacobian
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_one, Matrix.det_one, Fintype.card_unit, pow_one, mul_one, mul_one,
    Fintype.card_sum, Fintype.card_unit, neg_mul, inv_pow, ← mul_inv_rev, ← pow_add]
  congr 3
  omega

/-- The affine independent coordinates really use the reciprocal chart,
up to the fixed translation at the base point of the slice. -/
theorem project_linePoint_reciprocal (A : Anchors m) (y v : Fin m → ℝ)
    (u : Facet A → ℝ) (hv : project A v = reciprocalCoordinates u 1) (t : ℝ) :
    project A (linePoint y v t⁻¹) = project A y + reciprocalCoordinates u t := by
  change project A (y + t⁻¹ • v) = _
  rw [map_add, LinearMap.map_smul, hv]
  congr 1
  funext j
  rcases j with (_ | j) <;> simp [reciprocalCoordinates]

theorem projectiveForm_eq_regularExtension (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (A : Anchors m) (y v : Fin m → ℝ) (u : Facet A → ℝ)
    (hSum : ∑ i, v i = 0)
    (hn : ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → slope v I ≠ 0)
    {t : ℝ} (ht : t ≠ 0)
    (hRegular : ∀ I ∈ facets m, (homogenizedSlack c y v I).eval t ≠ 0) :
    (amplitude (slack c (linePoint y v t⁻¹)) Finset.univ • coordinateVolume (Parent A))
      (reciprocalJacobian u t) = -radialExtension c y v t := by
  simp only [AlternatingMap.smul_apply, coordinateVolume_apply, smul_eq_mul,
    reciprocalJacobian_det, parent_card, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [mul_neg, ← div_eq_mul_inv, radialExtension_eq_amplitude hm c y v hSum hn ht hRegular]

/-- A single extension works jointly in the reciprocal variable and the
direction at generic infinity, rather than just along one transverse curve. -/
theorem projectiveForm_hasContinuousExtension (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (A : Anchors m) (y v : Fin m → ℝ)
    (hn : ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → slope v I ≠ 0) :
    ∃ g : ((Fin m → ℝ) × ℝ) → ℝ, ContinuousAt g (v, 0) ∧
      ∀ (w : Fin m → ℝ) (u : Facet A → ℝ) (t : ℝ),
        (∑ i, w i = 0) →
        (∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → slope w I ≠ 0) →
        t ≠ 0 →
        (∀ I ∈ facets m, (homogenizedSlack c y w I).eval t ≠ 0) →
        (amplitude (slack c (linePoint y w t⁻¹)) Finset.univ • coordinateVolume (Parent A))
          (reciprocalJacobian u t) = g (w, t) := by
  refine ⟨fun q => -radialExtension c y q.1 q.2, ?_, ?_⟩
  · apply (radialExtension_continuousAt c y v 0 _).neg
    intro I hI
    obtain ⟨hIn, hIp, _⟩ := (mem_facets I).mp hI
    simpa [homogenizedSlack] using hn I hIn hIp
  · intro w u t hSum hNonzero ht hRegular
    exact projectiveForm_eq_regularExtension hm c A y w u hSum hNonzero ht hRegular

/-- The actual oriented top-form coefficient stays finite along any generic
transversal to the projective hyperplane at infinity. -/
theorem projectiveForm_tendsto_at_generic_infinity (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (A : Anchors m) (y v : Fin m → ℝ) (u : Facet A → ℝ)
    (hSum : ∑ i, v i = 0)
    (hn : ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → slope v I ≠ 0) :
    Tendsto (fun t : ℝ =>
      (amplitude (slack c (linePoint y v t⁻¹)) Finset.univ • coordinateVolume (Parent A))
        (reciprocalJacobian u t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-radialExtension c y v 0)) := by
  have h := (amplitude_projective_coefficient_tendsto hm c y v hSum hn).neg
  convert h using 1
  funext t
  simp only [AlternatingMap.smul_apply, coordinateVolume_apply, smul_eq_mul,
    reciprocalJacobian_det, parent_card, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [mul_neg, div_eq_mul_inv]

end
end MarkovScattering.WordCanonicalForm
