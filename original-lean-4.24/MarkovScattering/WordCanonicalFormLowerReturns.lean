import MarkovScattering.WordCanonicalForm
import MarkovScattering.WordRestrictedReturn
import MarkovScattering.WordCatalanFacetFactorization

/-! # The lower observed forms in the actual facet product -/

namespace MarkovScattering.WordCanonicalForm

open WordGeometry WordResidue WordPlanarTrees WordChain
open scoped BigOperators

noncomputable section

variable {m : ℕ}

/-- The two lower top forms come from the independently computed true traces.
The imported trace factors also cover zero-dimensional triangular factors. -/
theorem channelResidueForm_eq_lowerTraceForms (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (A : Anchors m) (y : Fin m → ℝ) (w : State m) (hw : letters w = A.J)
    (hI : Interval A.J) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hFacet : y ∈ intervalFace c A.J)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ A.J → 0 < slack c y I) :
    channelResidueForm c A y =
      productTopForm (restrictedReturnFactor c y hm A.J hI hc hFacet.1.2 hFacet.2 hRest)
        (contractedReturnFactor c y hm hc ((mem_slice c y).mp hFacet.1.1) hFacet.1.2
          w hw (fun h => A.outer_not_mem (h ▸ Finset.mem_univ A.outer)) hFacet.2 hRest) := by
  rw [restrictedReturnFactor_eq_amplitude, contractedReturnFactor_eq_amplitude _ _ _ _ _ _ _ _ _ hI]
  rfl

/-- The same two factors are the top forms of the geometric restricted and
contracted regions in their separate free-coordinate charts. -/
theorem channelResidueForm_eq_geometricFactorForms (c : Finset (Fin m) → ℝ)
    (A : Anchors m) (y : Fin m → ℝ) (hI : Interval A.J) (hFacet : y ∈ intervalFace c A.J)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ A.J → 0 < slack c y I) :
    channelResidueForm c A y =
      productTopForm
        (amplitude (slack (innerWeights c A.J) (facetCoordinates c A.J y).1) Finset.univ)
        (amplitude (slack (outerWeights c A.J) (facetCoordinates c A.J y).2) Finset.univ) := by
  have hN (U : Finset (Fin m)) (hU : U ⊂ A.J) (hUn : U.Nonempty) : slack c y U ≠ 0 :=
    (other_subset_pos_of_single_facet c y A.J hFacet.1.2 hRest U hUn
      (Finset.ssubset_of_ssubset_of_subset hU (Finset.subset_univ _)).ne hU.ne).ne'
  unfold channelResidueForm
  rw [facetCoordinates_apply, restricted_amplitude_eq_inner_amplitude c y A.J hI hN,
    contractedDatum_eq_outerSlack c y A.J hFacet.2]

end
end MarkovScattering.WordCanonicalForm
