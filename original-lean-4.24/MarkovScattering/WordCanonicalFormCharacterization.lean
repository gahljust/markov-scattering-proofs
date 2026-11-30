import MarkovScattering.WordCanonicalFormStochastic

/-! # Characterization by oriented facet residues -/

namespace MarkovScattering.WordCanonicalForm

open WordGeometry WordResidue WordPlanarTrees WordCanonicalUniqueness
open scoped BigOperators

noncomputable section

variable {m : ℕ}

/-- In the regular part of the facet, cancel the selected simple pole and
insert its unit slack normal before reading the tangent top form. -/
def candidateResidue (c : Finset (Fin m) → ℝ) (p : MvPolynomial (Fin m) ℝ)
    (A : Anchors m) (z : Fin m → ℝ) : TopForm (Facet A) :=
  (MvPolynomial.eval z p / (∏ J ∈ (facets m).erase A.J, slack c z J)) •
    coordinateVolume (Facet A)

theorem candidateResidue_on_standardFrame (c : Finset (Fin m) → ℝ) (p : MvPolynomial (Fin m) ℝ)
    (A : Anchors m) (z : Fin m → ℝ) :
    candidateResidue c p A z (1 : Matrix (Facet A) (Facet A) ℝ) =
      MvPolynomial.eval z p / (∏ J ∈ (facets m).erase A.J, slack c z J) := by
  simp [candidateResidue, coordinateVolume_apply]

/-- This algebraic residue is precisely the regularized normal evaluation
of the candidate top form wherever the parent form is regular. -/
theorem candidateResidue_eq_scaled_normal_eval (c : Finset (Fin m) → ℝ)
    (p : MvPolynomial (Fin m) ℝ) (A : Anchors m) (y : Fin m → ℝ) (hA : A.J ∈ facets m)
    (hn : slack c y A.J ≠ 0) (v : Facet A → Facet A → ℝ) :
    candidateResidue c p A y v =
      slack c y A.J * (multivariateCandidate c p y • sliceVolume A)
        (fun j => tangentLift A (normalFirstFrame v j)) := by
  simp only [candidateResidue, multivariateCandidate, AlternatingMap.smul_apply,
    smul_eq_mul, sliceVolume_on_facet_frame, ← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase (facets m) (slack c y) hA, mul_div_assoc',
    mul_div_mul_left _ _ hn]

/-- At every relative-interior facet point, the normal-first residue equals
the inner-first product of the independently enumerated lower forms. -/
def HasPhysicalFormResidues (c : Finset (Fin m) → ℝ) (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ (A : Anchors m), A.J ∈ facets m → ∀ z, z ∈ kinematicRegion c → slack c z A.J = 0 →
    (∀ J ∈ (facets m).erase A.J, 0 < slack c z J) →
    candidateResidue c p A z = channelResidueForm c A z

private theorem physicalLowerProduct (c : Finset (Fin m) → ℝ) (J : Finset (Fin m))
    (hI : Interval J) (z : Fin m → ℝ) (hz : z ∈ kinematicRegion c)
    (hzero : slack c z J = 0) (hrest : ∀ I ∈ (facets m).erase J, 0 < slack c z I) :
    rootOrderSum (slack c z) J * rootOrderSum (contractedSlack (slack c z) J) (outside J) =
      amplitude (slack c z) J * amplitude (contractedDatum (slack c z) J) Finset.univ := by
  apply residueProduct_eq_lowerAmplitudes _ J hI hzero (slack_additive c z)
  intro U hU hp hne
  apply (other_subset_pos_of_single_facet c z J hz.2 _ U hU hp.ne hne).ne'
  intro I hIn hIp hIc hIJ
  exact hrest I (Finset.mem_erase.mpr ⟨hIJ, (mem_facets I).mpr ⟨hIn, hIp, hIc⟩⟩)

theorem physicalFormResidues_iff_scalar (c : Finset (Fin m) → ℝ)
    (p : MvPolynomial (Fin m) ℝ) :
    HasPhysicalFormResidues c p ↔ HasPhysicalFacetData c p := by
  constructor
  · intro h J hJ z hz hzero hrest
    obtain ⟨⟨a, ha⟩, hProper, hInt⟩ := (mem_facets J).mp hJ
    have hOutside : (outside J).Nonempty := by
      exact Finset.sdiff_nonempty.mpr
        (fun h => hProper (Finset.Subset.antisymm (Finset.subset_univ _) h))
    obtain ⟨b, hb⟩ := hOutside
    let A : Anchors m := ⟨J, a, b, ha, (Finset.mem_sdiff.mp hb).2⟩
    have hF := congrArg (fun F : TopForm (Facet A) =>
      F (1 : Matrix (Facet A) (Facet A) ℝ)) (h A hJ z hz hzero hrest)
    change candidateResidue c p A z (1 : Matrix (Facet A) (Facet A) ℝ) =
      channelResidueForm c A z (1 : Matrix (Facet A) (Facet A) ℝ) at hF
    rw [candidateResidue_on_standardFrame] at hF
    change MvPolynomial.eval z p / (∏ I ∈ (facets m).erase J, slack c z I) =
      rootOrderSum (slack c z) J * rootOrderSum (contractedSlack (slack c z) J) (outside J)
    rw [physicalLowerProduct c J hInt z hz hzero hrest]
    simpa [channelResidueForm, productTopForm, coordinateVolume_apply, A] using hF
  · intro h A hA z hz hzero hrest
    unfold candidateResidue channelResidueForm productTopForm
    rw [h A.J hA z hz hzero hrest]
    rw [← physicalLowerProduct c A.J ((mem_facets _).mp hA).2.2 z hz hzero hrest]
    rfl

/-- The fixed simple-pole and degree class has a canonical oriented top form.
Its independently specified inputs are the two lower forms at each facet. -/
theorem canonical_form_exists_unique_value (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    (∃ p : MvPolynomial (Fin m) ℝ,
      p.totalDegree < (facets m).card ∧ HasPhysicalFormResidues c p) ∧
    ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree < (facets m).card →
      HasPhysicalFormResidues c p → ∀ (A : Anchors m) (y : Fin m → ℝ)
        (hy : ∑ i, y i = scale c) (hi : InInterior c y),
      multivariateCandidate c p y • sliceVolume A = observationForm hm c A y hc hy hi := by
  constructor
  · exact ⟨canonicalNumerator c, (canonicalNumerator_admissible hm c).1,
      (physicalFormResidues_iff_scalar c _).mpr (canonicalNumerator_hasPhysicalFacetData c)⟩
  · intro p hp hres A y hy hi
    exact candidateForm_eq_observationForm hm c A hc p hp
      ((physicalFormResidues_iff_scalar c _).mp hres) y hy hi

end
end MarkovScattering.WordCanonicalForm
