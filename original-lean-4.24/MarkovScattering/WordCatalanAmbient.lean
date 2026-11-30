import MarkovScattering.WordCatalanVertices
import MarkovScattering.ZeroOneHull

open scoped BigOperators Pointwise

namespace MarkovScattering.WordGeometry

open Module WordChain WordPlanarTrees

variable {m : ℕ}

private def adjacentSum : (Fin m → ℝ) →ₗ[ℝ] ℝ := ∑ a, LinearMap.proj a

@[simp] private theorem adjacentSum_apply (x : Fin m → ℝ) :
    adjacentSum x = ∑ a, x a := by simp [adjacentSum]

private theorem adjacentSum_surjective (hm : 0 < m) :
    Function.Surjective (adjacentSum (m := m)) := by
  intro r
  let a : Fin m := ⟨0,hm⟩
  refine ⟨fun b => if a = b then r else 0, ?_⟩
  simp [Finset.sum_ite_eq]

/-- The adjacent-coordinate slice has the expected m - 1 independent directions. -/
theorem slice_direction_finrank (c : Finset (Fin m) → ℝ) (hm : 0 < m) :
    finrank ℝ (slice c).direction = m - 1 := by
  obtain ⟨p,hp⟩ := adjacentSum_surjective hm (scale c)
  have hp' : p ∈ slice c := (mem_slice _ _).mpr (by simpa using hp)
  have hEq : (slice c).direction = LinearMap.ker (adjacentSum (m := m)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨q,hq,heq⟩ := (AffineSubspace.mem_direction_iff_eq_vsub_right hp' v).mp hv
      change v = q - p at heq
      apply LinearMap.mem_ker.mpr
      rw [heq, map_sub, hp]
      have hSum := (mem_slice _ _).mp hq
      simp [hSum]
    · intro hv
      apply (AffineSubspace.mem_direction_iff_eq_vsub_right hp' v).mpr
      refine ⟨v+p, (mem_slice _ _).mpr ?_, vsub_eq_sub (v+p) p ▸ (add_sub_cancel_right v p).symm⟩
      have h0 : adjacentSum v = 0 := LinearMap.mem_ker.mp hv
      have hSum : adjacentSum (v+p) = scale c := by rw [map_add,h0,hp,zero_add]
      simpa using hSum
  rw [hEq]
  have h := (adjacentSum (m := m)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (adjacentSum_surjective hm), finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- The Markov section considered as a set of transition matrices. -/
noncomputable def sectionImage (c : Finset (Fin m) → ℝ) : Set (State m → State m → ℝ) :=
  affineKernel c '' kinematicRegion c

theorem sectionImage_eq_affine_intersection (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    sectionImage c = ((slice c).map (affineKernel c) : Set (State m → State m → ℝ)) ∩
      stochasticRegion m :=
  (affine_section c hm hc).symm

/-- An injective affine map takes exactly the extreme points to extreme points
of its image. -/
theorem affine_extremePoints_image {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ᵃ[ℝ] W) (hf : Function.Injective f) (S : Set V) :
    (f '' S).extremePoints ℝ = f '' S.extremePoints ℝ := by
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩, he⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro a ha b hb hSeg
    have hImage : f x ∈ openSegment ℝ (f a) (f b) := by
      rw [← image_openSegment ℝ f a b]
      exact ⟨x,hSeg,rfl⟩
    exact hf (he ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ hImage)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x,hx.1,rfl⟩, ?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hSeg
    rw [← image_openSegment ℝ f a b] at hSeg
    obtain ⟨q,hq,hqx⟩ := hSeg
    have hq' : x ∈ openSegment ℝ a b := hf hqx ▸ hq
    exact congrArg f (hx.2 ha hb hq')

/-- The affine matrix section retains the Catalan count of geometric vertices. -/
theorem sectionImage_extremePoints_ncard (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ((sectionImage c).extremePoints ℝ).ncard = catalan m := by
  unfold sectionImage
  rw [affine_extremePoints_image _ (affineKernel_injective c hm (scale_pos c hm hc)),
    Set.ncard_image_of_injective _ (affineKernel_injective c hm (scale_pos c hm hc))]
  exact extremePoints_ncard_catalan c hm hc

private def flatten : (State m → State m → ℝ) ≃ₗ[ℝ] ((State m × State m) → ℝ) where
  toFun f := fun p => f p.1 p.2
  invFun f := fun w v => f (w,v)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def flatKernel (c : Finset (Fin m) → ℝ) :
    (Fin m → ℝ) →ᵃ[ℝ] ((State m × State m) → ℝ) :=
  flatten.toLinearMap.toAffineMap.comp (affineKernel c)

private theorem flatKernel_injective (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    Function.Injective (flatKernel c) :=
  flatten.injective.comp (affineKernel_injective c hm (scale_pos c hm hc))

private theorem flatSlice_direction_finrank_le (c : Finset (Fin m) → ℝ) (hm : 0 < m) :
    finrank ℝ ((slice c).map (flatKernel c)).direction ≤ m - 1 := by
  rw [AffineSubspace.map_direction, ← slice_direction_finrank c hm]
  exact Submodule.finrank_map_le _ _

/-- Applying the 0/1 affine dimension bound to the actual section, its
Catalan-many geometric vertices cannot all have entries in {0,1}. -/
theorem not_all_section_extremes_zeroOne (c : Finset (Fin m) → ℝ) (hm : 3 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ¬ ∀ P ∈ (sectionImage c).extremePoints ℝ, ∀ w v, P w v = 0 ∨ P w v = 1 := by
  classical
  intro hZeroOne
  have hm₂ : 2 ≤ m := by omega
  have hm₀ : 0 < m := by omega
  let f := flatKernel c
  let H := (slice c).map f
  let E := (trees (Finset.univ : Finset (Fin m))).image fun T => f (treePoint c T)
  have hCard : E.card = catalan m := by
    rw [Finset.card_image_of_injOn, univ_trees_card_catalan]
    intro T hT U hU he
    exact treePoint_injOn c hc hT hU (flatKernel_injective c hm₂ hc he)
  have hE : ∀ p ∈ E, ∀ i, p i = 0 ∨ p i = 1 := by
    intro p hp i
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hp
    have hy := treePoint_extreme c (fun I hI => (hc I hI).le) ((mem_trees _ _).mp hT)
    have hP : affineKernel c (treePoint c T) ∈ (sectionImage c).extremePoints ℝ := by
      unfold sectionImage
      rw [affine_extremePoints_image _ (affineKernel_injective c hm₂ (scale_pos c hm₂ hc))]
      exact ⟨_,hy,rfl⟩
    exact hZeroOne _ hP i.1 i.2
  have hSub : vectorSpan ℝ (E : Set ((State m × State m) → ℝ)) ≤ H.direction := by
    rw [AffineSubspace.direction_eq_vectorSpan]
    apply vectorSpan_mono
    intro p hp
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hp
    have hy := treePoint_mem_region c (fun I hI => (hc I hI).le) ((mem_trees _ _).mp hT)
    exact AffineSubspace.mem_map_of_mem _ hy.1
  have hDim := (Submodule.finrank_mono hSub).trans (flatSlice_direction_finrank_le c hm₀)
  have hUpper := ZeroOneHull.card_le_two_pow_finrank E hE
  rw [hCard] at hUpper
  have hLower := ZeroOneHull.two_pow_lt_catalan (d := m - 1) (by omega)
  have hEq : m - 1 + 1 = m := by omega
  rw [hEq] at hLower
  exact absurd (hUpper.trans (Nat.pow_le_pow_right (by norm_num) hDim)) (not_le_of_gt hLower)

/-- The actual positive interval section cannot be the convex hull of ambient
Markov-polytope vertices. The argument uses its Catalan count and affine dimension. -/
theorem section_ne_convexHull_ambient_vertices (c : Finset (Fin m) → ℝ) (hm : 3 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (A : Set (State m → State m → ℝ)) (hA : A ⊆ (stochasticRegion m).extremePoints ℝ) :
    sectionImage c ≠ convexHull ℝ A := by
  intro h
  apply not_all_section_extremes_zeroOne c hm hc
  intro P hp w v
  rw [h] at hp
  exact ZeroOneHull.entry_zero_or_one_of_extreme (hA (extremePoints_convexHull_subset hp)) w v

end MarkovScattering.WordGeometry
