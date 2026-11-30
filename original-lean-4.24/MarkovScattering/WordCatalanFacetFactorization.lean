import MarkovScattering.WordCatalanFacetData
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators Topology
open Filter

namespace MarkovScattering.WordGeometry

open WordPlanarTrees WordResidue

variable {m : ℕ}

/-- The triangle region (one gap) has one vertex, and larger regions have the
Catalan count from the planar binary-tree bijection. -/
theorem region_extremePoints_ncard_catalan (c : Finset (Fin m) → ℝ) (hm : 0 < m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ((kinematicRegion c).extremePoints ℝ).ncard = catalan m := by
  by_cases h : 2 ≤ m
  · exact extremePoints_ncard_catalan c h hc
  · have he : m = 1 := by omega
    subst m
    have hRegion : kinematicRegion c = {fun _ => scale c} := by
      ext y
      constructor
      · intro hy
        apply Set.mem_singleton_iff.mpr
        funext i
        have hEq : i = 0 := Fin.eq_zero i
        rw [hEq]
        simpa only [Fin.sum_univ_one] using ((mem_slice _ _).mp hy.1)
      · intro hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        refine ⟨(mem_slice _ _).mpr (by simp),?_⟩
        intro S hS hProper _
        obtain ⟨i,hi⟩ := hS
        have hFull : S = Finset.univ := Finset.eq_univ_of_forall fun j =>
          (Subsingleton.elim i j) ▸ hi
        exact (hProper hFull).elim
    rw [hRegion,extremePoints_singleton,Set.ncard_singleton,catalan_one]

/-- At every facet the number of geometric vertices is the product of the
two lower Catalan numbers. -/
theorem intervalFace_vertex_count (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (J : Finset (Fin m)) (hn : J.Nonempty) (hp : J ≠ Finset.univ) (hi : Interval J) :
    ((intervalFace c J).extremePoints ℝ).ncard =
      catalan J.card * catalan (outside J).card := by
  let e := facetCoordinates c J
  have hEx := affine_extremePoints_image e.toAffineMap e.injective (intervalFace c J)
  have hProd := facetCoordinates_image_product c (fun I hI => (hc I hI).le) J hi
  change (e '' intervalFace c J) =
    kinematicRegion (innerWeights c J) ×ˢ kinematicRegion (outerWeights c J) at hProd
  calc
    _ = (e '' (intervalFace c J).extremePoints ℝ).ncard :=
      (Set.ncard_image_of_injective _ e.injective).symm
    _ = ((e '' intervalFace c J).extremePoints ℝ).ncard :=
      congrArg Set.ncard hEx.symm
    _ = _ := by
      rw [hProd,extremePoints_prod,Set.ncard_prod]
      rw [region_extremePoints_ncard_catalan (innerWeights c J) (Finset.card_pos.mpr hn)
        (innerWeights_pos c hc J hi),
        region_extremePoints_ncard_catalan (outerWeights c J) (outside_card_pos hp)
          (outerWeights_pos c hc J)]

/-- Passing to consecutive labels for the inner polygon preserves its scalar
diagram sum. The set argument in the original diagram sum is the cut interval. -/
theorem restricted_amplitude_eq_inner_amplitude (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (J : Finset (Fin m)) (hi : Interval J)
    (hN : ∀ U, U ⊂ J → U.Nonempty → slack c y U ≠ 0) :
    amplitude (slack c y) J =
      amplitude (slack (innerWeights c J) (pullCoordinates J y)) Finset.univ := by
  have hNZ (A : Finset (Fin J.card)) (hp : A ⊂ Finset.univ) (hn : A.Nonempty) :
      slack (innerWeights c J) (pullCoordinates J y) A ≠ 0 := by
    rw [← restrictedDatum_eq_innerSlack c y J hi]
    apply hN _ _ hn.map
    refine Finset.ssubset_iff_subset_ne.mpr ⟨gapEmbedding_map_subset J A,?_⟩
    intro he
    exact hp.ne (Finset.map_injective _ (he.trans (gapEmbedding_map_univ J).symm))
  calc
    _ = rootOrderSum (slack c y) J :=
      (rootOrderSum_eq_amplitude _ _ hi ((slack_additive c y).mono (Finset.subset_univ _)) hN).symm
    _ = rootOrderSum (slack (innerWeights c J) (pullCoordinates J y)) Finset.univ := by
      rw [← restrictedDatum_eq_innerSlack c y J hi]
      have h := rootOrderSum_map (gapEmbedding J).toEmbedding (slack c y) Finset.univ
      rw [gapEmbedding_map_univ] at h
      exact h
    _ = _ := rootOrderSum_eq_amplitude _ _ (interval_univ _)
      (slack_additive _ _) (fun A => hNZ A)

/-- The two geometric lower factors of a channel facet supply the normalized
trace residue, with their actual restricted and grouped interval weights. -/
theorem tendsto_facet_normalized_return_geometric_factors {A : Type*} {f : Filter A}
    (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : A → Fin m → ℝ) (y₀ : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∀ a, ∑ i, y a i = scale c) (hInt : ∀ a, InInterior c (y a))
    (hY : ∀ i, Tendsto (fun a => y a i) f (𝓝 (y₀ i)))
    {J : Finset (Fin m)} (hn : J.Nonempty) (hp : J ≠ Finset.univ) (hi : Interval J)
    (hFacet : y₀ ∈ intervalFace c J)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y₀ I) :
    Tendsto (fun a => slack c (y a) J *
      ((planarReturn hm c (y a) hc (hsum a) (hInt a) - 1) / scale c ^ (m-1))) f
      (𝓝 (amplitude (slack (innerWeights c J) (facetCoordinates c J y₀).1) Finset.univ *
        amplitude (slack (outerWeights c J) (facetCoordinates c J y₀).2) Finset.univ)) := by
  have hN (U : Finset (Fin m)) (hU : U ⊂ J) (hUn : U.Nonempty) : slack c y₀ U ≠ 0 :=
    (other_subset_pos_of_single_facet c y₀ J hFacet.1.2 hRest U hUn
      (Finset.ssubset_of_ssubset_of_subset hU (Finset.subset_univ _)).ne hU.ne).ne'
  rw [facetCoordinates_apply, ← restricted_amplitude_eq_inner_amplitude c y₀ J hi hN,
    ← contractedDatum_eq_outerSlack c y₀ J hFacet.2]
  exact tendsto_facet_mul_normalized_return_lowerAmplitudes hm c y y₀ hc hsum hInt hY
    hn hp hi hFacet.2 hFacet.1.2 hRest

end MarkovScattering.WordGeometry
