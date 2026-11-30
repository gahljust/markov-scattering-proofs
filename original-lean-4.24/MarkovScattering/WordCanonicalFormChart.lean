import MarkovScattering.WordCanonicalFormVolume
import MarkovScattering.WordCatalanFacetProduct

/-! # The adapted volume coordinates on the interval slice -/

namespace MarkovScattering.WordCanonicalForm

open WordGeometry WordResidue
open scoped BigOperators

noncomputable section

variable {m : ℕ}

/-- One eliminated coordinate in each part of a proper channel. -/
structure Anchors (m : ℕ) where
  J : Finset (Fin m)
  inner : Fin m
  outer : Fin m
  inner_mem : inner ∈ J
  outer_not_mem : outer ∉ J

abbrev InsideFree (A : Anchors m) := {i // i ∈ A.J.erase A.inner}
abbrev OutsideFree (A : Anchors m) := {i // i ∈ (outside A.J).erase A.outer}
abbrev Parent (A : Anchors m) := ParentCoordinates (InsideFree A) (OutsideFree A)
abbrev Facet (A : Anchors m) := FacetCoordinates (InsideFree A) (OutsideFree A)

def freeIndex (A : Anchors m) : Facet A → Fin m :=
  Sum.elim Subtype.val Subtype.val

private theorem outside_iff (J : Finset (Fin m)) (i : Fin m) :
    i ∈ outside J ↔ i ∉ J := by simp [outside]

private theorem anchors_ne (A : Anchors m) : A.inner ≠ A.outer :=
  fun h => A.outer_not_mem (h ▸ A.inner_mem)

theorem parent_card (A : Anchors m) : Fintype.card (Parent A) = m - 1 := by
  have hInside : 0 < A.J.card := Finset.card_pos.mpr ⟨A.inner, A.inner_mem⟩
  have hOutside : 0 < (outside A.J).card :=
    Finset.card_pos.mpr ⟨A.outer, (outside_iff _ _).mpr A.outer_not_mem⟩
  have hSplit : (outside A.J).card = m - A.J.card := by
    simp [outside, Finset.card_sdiff]
  change Fintype.card (Unit ⊕ (InsideFree A ⊕ OutsideFree A)) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
  rw [show Fintype.card (InsideFree A) = (A.J.erase A.inner).card from Fintype.card_coe _,
    show Fintype.card (OutsideFree A) = ((outside A.J).erase A.outer).card from Fintype.card_coe _]
  rw [Finset.card_erase_of_mem A.inner_mem,
    Finset.card_erase_of_mem ((outside_iff _ _).mpr A.outer_not_mem)]
  omega

/-- Independent coordinates on the affine slice, with the inner anchor first. -/
def project (A : Anchors m) : (Fin m → ℝ) →ₗ[ℝ] (Parent A → ℝ) where
  toFun y j := match j with
    | .inl _ => y A.inner
    | .inr i => y (freeIndex A i)
  map_add' y z := by funext j; cases j <;> rfl
  map_smul' r y := by funext j; cases j <;> rfl

private def tangentCoordinate (A : Anchors m) (i : Fin m) :
    (Parent A → ℝ) →ₗ[ℝ] ℝ :=
  if hI : i ∈ A.J then
    if hA : i = A.inner then
      LinearMap.proj (.inl ()) - ∑ j : InsideFree A, LinearMap.proj (.inr (.inl j))
    else LinearMap.proj (.inr (.inl ⟨i, Finset.mem_erase.mpr ⟨hA, hI⟩⟩))
  else
    if hA : i = A.outer then
      -LinearMap.proj (.inl ()) - ∑ j : OutsideFree A, LinearMap.proj (.inr (.inr j))
    else LinearMap.proj (.inr (.inr ⟨i, Finset.mem_erase.mpr ⟨hA, (outside_iff _ _).mpr hI⟩⟩))

/-- The derivative of the chart with normal coordinate equal to channel slack. -/
def tangentLift (A : Anchors m) : (Parent A → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi (tangentCoordinate A)

@[simp] theorem tangentLift_inner_anchor (A : Anchors m) (x : Parent A → ℝ) :
    tangentLift A x A.inner = x (.inl ()) - ∑ j : InsideFree A, x (.inr (.inl j)) := by
  simp [tangentLift, tangentCoordinate, A.inner_mem]

@[simp] theorem tangentLift_outer_anchor (A : Anchors m) (x : Parent A → ℝ) :
    tangentLift A x A.outer = -x (.inl ()) - ∑ j : OutsideFree A, x (.inr (.inr j)) := by
  simp [tangentLift, tangentCoordinate, A.outer_not_mem]

@[simp] theorem tangentLift_inner_free (A : Anchors m) (x : Parent A → ℝ)
    (j : InsideFree A) : tangentLift A x j.val = x (.inr (.inl j)) := by
  have h := Finset.mem_erase.mp j.property
  simp [tangentLift, tangentCoordinate, h.1, h.2]

@[simp] theorem tangentLift_outer_free (A : Anchors m) (x : Parent A → ℝ)
    (j : OutsideFree A) : tangentLift A x j.val = x (.inr (.inr j)) := by
  have h := Finset.mem_erase.mp j.property
  have hNot := (outside_iff _ _).mp h.2
  simp [tangentLift, tangentCoordinate, h.1, hNot]

theorem project_tangentLift (A : Anchors m) :
    (project A).comp (tangentLift A) =
      (facetShear (InsideFree A) (OutsideFree A)).vecMulLinear := by
  apply LinearMap.ext
  intro x
  funext i
  rcases i with (_ | i)
  · simpa [project] using (facetShear_apply_normal x).symm
  · cases i <;>
      simp [project, freeIndex, facetShear_apply_tangent]

private theorem sum_tangent_inner (A : Anchors m) (x : Parent A → ℝ) :
    (∑ i ∈ A.J, tangentLift A x i) = x (.inl ()) := by
  rw [← Finset.sum_erase_add _ _ A.inner_mem,
    ← Finset.sum_attach (A.J.erase A.inner) (tangentLift A x)]
  simp

private theorem sum_tangent_outer (A : Anchors m) (x : Parent A → ℝ) :
    (∑ i ∈ outside A.J, tangentLift A x i) = -x (.inl ()) := by
  have hOuter := (outside_iff A.J A.outer).mpr A.outer_not_mem
  rw [← Finset.sum_erase_add _ _ hOuter,
    ← Finset.sum_attach ((outside A.J).erase A.outer) (tangentLift A x)]
  simp

theorem sum_tangentLift (A : Anchors m) (x : Parent A → ℝ) :
    (∑ i, tangentLift A x i) = 0 := by
  have h := Finset.sum_sdiff (f := tangentLift A x) (Finset.subset_univ A.J)
  change (∑ i ∈ outside A.J, tangentLift A x i) + (∑ i ∈ A.J, tangentLift A x i) = _ at h
  rw [sum_tangent_inner, sum_tangent_outer, neg_add_cancel] at h
  exact h.symm

/-- An origin on the affine hyperplane supporting the chosen facet. -/
def facetOrigin (c : Finset (Fin m) → ℝ) (A : Anchors m) : Fin m → ℝ :=
  Pi.single A.inner (containedMass c A.J) +
    Pi.single A.outer (scale c - containedMass c A.J)

/-- The adapted chart, with slack as its first coordinate. -/
def point (c : Finset (Fin m) → ℝ) (A : Anchors m) (x : Parent A → ℝ) : Fin m → ℝ :=
  facetOrigin c A + tangentLift A x

theorem point_mem_slice (c : Finset (Fin m) → ℝ) (A : Anchors m) (x : Parent A → ℝ) :
    point c A x ∈ slice c := by
  rw [mem_slice]
  simp only [point, facetOrigin, Pi.add_apply, Finset.sum_add_distrib, sum_tangentLift]
  simp

theorem slack_point (c : Finset (Fin m) → ℝ) (A : Anchors m) (x : Parent A → ℝ) :
    slack c (point c A x) A.J = x (.inl ()) := by
  change (∑ i ∈ A.J, point c A x i) - containedMass c A.J = _
  simp only [point, facetOrigin, Pi.add_apply, Finset.sum_add_distrib, sum_tangent_inner]
  simp [A.inner_mem, A.outer_not_mem]

private theorem free_ne_inner (A : Anchors m) (i : Facet A) :
    freeIndex A i ≠ A.inner := by
  rcases i with (i | i)
  · exact (Finset.mem_erase.mp i.property).1
  · intro h
    change i.val = A.inner at h
    exact (outside_iff _ _).mp (Finset.mem_erase.mp i.property).2 (h ▸ A.inner_mem)

private theorem free_ne_outer (A : Anchors m) (i : Facet A) :
    freeIndex A i ≠ A.outer := by
  rcases i with (i | i)
  · intro h
    change i.val = A.outer at h
    exact A.outer_not_mem (h ▸ (Finset.mem_erase.mp i.property).2)
  · exact (Finset.mem_erase.mp i.property).1

theorem point_free (c : Finset (Fin m) → ℝ) (A : Anchors m) (x : Parent A → ℝ)
    (i : Facet A) : point c A x (freeIndex A i) = x (.inr i) := by
  have h₁ := free_ne_inner A i
  have h₂ := free_ne_outer A i
  simp only [point, facetOrigin, Pi.add_apply, Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne h₂,
    zero_add]
  cases i <;> simp [freeIndex]

/-- Read the transverse slack and the free coordinates from a point of the slice. -/
def coordinates (c : Finset (Fin m) → ℝ) (A : Anchors m) (y : Fin m → ℝ) :
    Parent A → ℝ
  | .inl _ => slack c y A.J
  | .inr i => y (freeIndex A i)

theorem coordinates_point (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (x : Parent A → ℝ) :
    coordinates c A (point c A x) = x := by
  funext i
  rcases i with (_ | i)
  · exact slack_point c A x
  · exact point_free c A x i

theorem point_coordinates (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (y : Fin m → ℝ) (hy : y ∈ slice c) :
    point c A (coordinates c A y) = y := by
  let z := point c A (coordinates c A y)
  have hFree : ∀ i : Facet A, z (freeIndex A i) = y (freeIndex A i) :=
    fun i => point_free c A (coordinates c A y) i
  have hInner : ∑ i ∈ A.J.erase A.inner, z i = ∑ i ∈ A.J.erase A.inner, y i := by
    apply Finset.sum_congr rfl
    exact fun i hi => hFree (.inl ⟨i, hi⟩)
  have hSlack : slack c z A.J = slack c y A.J := slack_point c A (coordinates c A y)
  change (∑ i ∈ A.J, z i) - containedMass c A.J =
    (∑ i ∈ A.J, y i) - containedMass c A.J at hSlack
  rw [← Finset.sum_erase_add _ z A.inner_mem,
    ← Finset.sum_erase_add _ y A.inner_mem, hInner] at hSlack
  have hAnchor : z A.inner = y A.inner := by linarith only [hSlack]
  have hExcept : ∀ i, i ≠ A.outer → z i = y i := by
    intro i hi
    by_cases hj : i ∈ A.J
    · by_cases ha : i = A.inner
      · simpa only [ha] using hAnchor
      · exact hFree (.inl ⟨i, Finset.mem_erase.mpr ⟨ha, hj⟩⟩)
    · exact hFree (.inr ⟨i, Finset.mem_erase.mpr ⟨hi, (outside_iff _ _).mpr hj⟩⟩)
  have hRemaining : ∑ i ∈ Finset.univ.erase A.outer, z i =
      ∑ i ∈ Finset.univ.erase A.outer, y i := by
    apply Finset.sum_congr rfl
    exact fun i hi => hExcept i (Finset.mem_erase.mp hi).1
  have hTotal : ∑ i, z i = ∑ i, y i :=
    ((mem_slice c z).mp (point_mem_slice c A _)).trans ((mem_slice c y).mp hy).symm
  rw [← Finset.sum_erase_add Finset.univ z (Finset.mem_univ A.outer),
    ← Finset.sum_erase_add Finset.univ y (Finset.mem_univ A.outer), hRemaining] at hTotal
  funext i
  by_cases hi : i = A.outer
  · rw [hi]
    exact add_left_cancel hTotal
  · exact hExcept i hi

/-- The parametrization is an actual coordinate system on the slice. -/
def sliceCoordinates (c : Finset (Fin m) → ℝ) (A : Anchors m) :
    (Parent A → ℝ) ≃ {y // y ∈ slice c} where
  toFun x := ⟨point c A x, point_mem_slice c A x⟩
  invFun y := coordinates c A y
  left_inv := coordinates_point c A
  right_inv y := Subtype.ext (point_coordinates c A y y.property)

/-- The lower charts use the same free gaps as the imported product decomposition,
with one anchor omitted from each factor. -/
def lowerFree (B : Finset (Fin m)) (anchor : Fin m) (y : Fin B.card → ℝ)
    (i : {i // i ∈ B.erase anchor}) : ℝ :=
  y (Classical.choose (exists_gapEmbedding_preimage (Finset.mem_erase.mp i.property).2))

theorem lowerFree_pullCoordinates (B : Finset (Fin m)) (anchor : Fin m) (y : Fin m → ℝ)
    (i : {i // i ∈ B.erase anchor}) : lowerFree B anchor (pullCoordinates B y) i = y i := by
  unfold lowerFree
  rw [pullCoordinates_apply, Classical.choose_spec
    (exists_gapEmbedding_preimage (Finset.mem_erase.mp i.property).2)]

theorem coordinates_splitCoordinates (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (y : Fin m → ℝ) :
    (fun i : Facet A => coordinates c A y (.inr i)) =
      Sum.elim (lowerFree A.J A.inner (splitCoordinates A.J y).1)
        (lowerFree (outside A.J) A.outer (splitCoordinates A.J y).2) := by
  funext i
  rcases i with (i | i) <;> simp [coordinates, splitCoordinates_apply, lowerFree_pullCoordinates, freeIndex]

theorem chart_facet_iff_product (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 ≤ c I) (x : Parent A → ℝ) :
    point c A x ∈ intervalFace c A.J ↔
      splitCoordinates A.J (point c A x) ∈
        innerChannelRegion c A.J ×ˢ outerChannelRegion c A.J :=
  mem_intervalFace_iff_split c hc A.J _

private def fullIndex (A : Anchors m) : Unit ⊕ Parent A → Fin m
  | .inl _ => A.outer
  | .inr (.inl _) => A.inner
  | .inr (.inr i) => freeIndex A i

private def locate (A : Anchors m) (i : Fin m) : Unit ⊕ Parent A :=
  if hOuter : i = A.outer then .inl ()
  else if hInner : i = A.inner then .inr (.inl ())
  else if hI : i ∈ A.J then
    .inr (.inr (.inl ⟨i, Finset.mem_erase.mpr ⟨hInner, hI⟩⟩))
  else
    .inr (.inr (.inr ⟨i, Finset.mem_erase.mpr ⟨hOuter, (outside_iff _ _).mpr hI⟩⟩))

/-- The normal slot and independent slots enumerate the original gap labels. -/
def fullIndexEquiv (A : Anchors m) : (Unit ⊕ Parent A) ≃ Fin m where
  toFun := fullIndex A
  invFun := locate A
  left_inv j := by
    rcases j with (_ | _ | i | i)
    · simp [fullIndex, locate]
    · simp [fullIndex, locate, anchors_ne A]
    · have hi := Finset.mem_erase.mp i.property
      have ho : i.val ≠ A.outer := fun h => A.outer_not_mem (h ▸ hi.2)
      simp [fullIndex, locate, freeIndex, hi.1, hi.2, ho]
    · have hi := Finset.mem_erase.mp i.property
      have hn := (outside_iff _ _).mp hi.2
      have ha : i.val ≠ A.inner := fun h => hn (h ▸ A.inner_mem)
      simp [fullIndex, locate, freeIndex, hi.1, hn, ha]
  right_inv i := by
    unfold locate
    split
    · rename_i h
      exact h.symm
    · split
      · rename_i h
        exact h.symm
      · split <;> rfl

@[simp] theorem fullIndexEquiv_outer (A : Anchors m) (u : Unit) :
    fullIndexEquiv A (.inl u) = A.outer := rfl

@[simp] theorem fullIndexEquiv_inner (A : Anchors m) (u : Unit) :
    fullIndexEquiv A (.inr (.inl u)) = A.inner := rfl

@[simp] theorem fullIndexEquiv_free (A : Anchors m) (i : Facet A) :
    fullIndexEquiv A (.inr (.inr i)) = freeIndex A i := rfl

/-- Exact oriented volume on the tangent lift of the stochastic parameter slice. -/
theorem adapted_volume (A : Anchors m) :
    ((coordinateVolume (Parent A)).compLinearMap (project A)).compLinearMap
      (tangentLift A) = coordinateVolume (Parent A) := by
  change (coordinateVolume (Parent A)).compLinearMap ((project A).comp (tangentLift A)) = _
  rw [project_tangentLift, facetShear_preserves_volume]

end
end MarkovScattering.WordCanonicalForm
