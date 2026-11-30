import MarkovScattering.WordCanonicalFormChart
import MarkovScattering.WordCanonicalUniquenessPhysical

/-! # The canonical top form from a normalized word-chain return -/

namespace MarkovScattering.WordCanonicalForm

open WordGeometry WordResidue WordPlanarTrees
open Filter
open scoped Topology BigOperators

noncomputable section

variable {m : ℕ}

/-- Top forms on the slice are represented by an ambient alternating map
which only reads the chosen independent coordinates. -/
abbrev SliceForm (A : Anchors m) := AlternatingMap ℝ (Fin m → ℝ) ℝ (Parent A)

/-- The usual oriented volume in the independent coordinates of the slice. -/
def sliceVolume (A : Anchors m) : SliceForm A :=
  (coordinateVolume (Parent A)).compLinearMap (project A)

def kinematicForm (c : Finset (Fin m) → ℝ) (A : Anchors m) (y : Fin m → ℝ) : SliceForm A :=
  amplitude (slack c y) Finset.univ • sliceVolume A

/-- The coefficient of the differential form is the normalized true trace return. -/
def observationForm (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (y : Fin m → ℝ) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hy : ∑ i, y i = scale c) (hi : InInterior c y) : SliceForm A :=
  ((planarReturn hm c y hc hy hi - 1) / scale c ^ (m - 1)) • sliceVolume A

theorem observationForm_eq_kinematicForm (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (A : Anchors m) (y : Fin m → ℝ) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hy : ∑ i, y i = scale c) (hi : InInterior c y) :
    observationForm hm c A y hc hy hi = kinematicForm c A y := by
  unfold observationForm kinematicForm
  rw [planar_trace_return_eq_tree_amplitude,
    add_comm 1, add_sub_cancel_right, mul_comm (scale c ^ (m - 1)),
    mul_div_cancel_right₀ _ (pow_ne_zero _ (scale_pos c hm hc).ne')]

/-- Normal-first insertion after lifting returns the intrinsic product volume. -/
theorem sliceVolume_on_facet_frame (A : Anchors m) (v : Facet A → Facet A → ℝ) :
    sliceVolume A (fun j => tangentLift A (normalFirstFrame v j)) =
      coordinateVolume (Facet A) v := by
  have h := congrArg
    (fun F : TopForm (Parent A) => F (normalFirstFrame v)) (adapted_volume A)
  exact h.trans (coordinateVolume_normalFirst v)

def channelResidueForm (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (y₀ : Fin m → ℝ) : TopForm (Facet A) :=
  productTopForm (amplitude (slack c y₀) A.J)
    (amplitude (contractedDatum (slack c y₀) A.J) Finset.univ)

/-- The lower amplitudes multiply as oriented top forms in the product
coordinates, including the unit normal Jacobian. -/
theorem channelResidueForm_on_product (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (y₀ : Fin m → ℝ) (u : InsideFree A → InsideFree A → ℝ)
    (v : OutsideFree A → OutsideFree A → ℝ) :
    channelResidueForm c A y₀ (productFrame u v) =
      (amplitude (slack c y₀) A.J • coordinateVolume (InsideFree A)) u *
      (amplitude (contractedDatum (slack c y₀) A.J) Finset.univ •
        coordinateVolume (OutsideFree A)) v :=
  productTopForm_apply _ _ u v

/-- The actual normalized return differential form has the factorized facet
residue. The convergence holds on every tangent frame, with the increasing
slack normal inserted first. -/
theorem observationForm_tendsto_facet_residue {T : Type*} {f : Filter T}
    (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (y : T → Fin m → ℝ) (y₀ : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∀ a, ∑ i, y a i = scale c) (hi : ∀ a, InInterior c (y a))
    (hY : ∀ i, Tendsto (fun a => y a i) f (𝓝 (y₀ i)))
    (hI : Interval A.J) (hZero : slack c y₀ A.J = 0) (hR : InRegion c y₀)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ A.J → 0 < slack c y₀ I)
    (v : Facet A → Facet A → ℝ) :
    Tendsto
      (fun a => slack c (y a) A.J *
        observationForm hm c A (y a) hc (hsum a) (hi a)
          (fun j => tangentLift A (normalFirstFrame v j))) f
      (𝓝 (channelResidueForm c A y₀ v)) := by
  have hJ : A.J.Nonempty := ⟨A.inner, A.inner_mem⟩
  have hp : A.J ≠ Finset.univ :=
    fun h => A.outer_not_mem (h ▸ Finset.mem_univ A.outer)
  have h := (tendsto_facet_mul_normalized_return_lowerAmplitudes hm c y y₀ hc hsum hi hY
    hJ hp hI hZero hR hRest).mul_const (coordinateVolume (Facet A) v)
  simpa only [observationForm, AlternatingMap.smul_apply, smul_eq_mul,
    sliceVolume_on_facet_frame, channelResidueForm, productTopForm, mul_assoc] using h

/-- The residue of each coefficient and the degree bound determine the entire
oriented top form on the physical interior. -/
theorem candidateForm_eq_observationForm (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (A : Anchors m) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (p : MvPolynomial (Fin m) ℝ)
    (hdeg : p.totalDegree < (WordCanonicalUniqueness.facets m).card)
    (hres : WordCanonicalUniqueness.HasPhysicalFacetData c p)
    (y : Fin m → ℝ) (hy : ∑ i, y i = scale c) (hi : InInterior c y) :
    WordCanonicalUniqueness.multivariateCandidate c p y • sliceVolume A =
      observationForm hm c A y hc hy hi := by
  rw [WordCanonicalUniqueness.multivariateCandidate_eq_return_of_physical_facets
    hm c hc p hdeg hres y hy hi]
  rfl

end
end MarkovScattering.WordCanonicalForm
