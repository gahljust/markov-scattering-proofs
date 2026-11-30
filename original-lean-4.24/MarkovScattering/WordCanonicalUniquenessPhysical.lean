import MarkovScattering.WordCanonicalUniquenessExistence
import Mathlib.Order.Interval.Set.Infinite

/-! # Physical relative-interior facet data suffice -/

namespace MarkovScattering.WordCanonicalUniqueness

open Polynomial WordGeometry WordPlanarTrees WordResidue Filter Set
open scoped BigOperators Topology

noncomputable section

variable {m : ℕ}

/-- Only the relative interiors of the actual positive facets are prescribed.
The common denominator removes the vanishing facet before evaluation. -/
def HasPhysicalFacetData (c : Finset (Fin m) → ℝ) (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ I ∈ facets m, ∀ z, z ∈ kinematicRegion c → slack c z I = 0 →
    (∀ J ∈ (facets m).erase I, 0 < slack c z J) →
    MvPolynomial.eval z p / (∏ J ∈ (facets m).erase I, slack c z J) =
      MarkovScattering.rootOrderSum (slack c z) I *
        MarkovScattering.rootOrderSum (contractedSlack (slack c z) I) (Finset.univ \ I)

private theorem polynomial_zero_of_eventually_eval_zero (p : Polynomial ℝ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), p.eval t = 0) : p = 0 := by
  by_contra hp
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  have hinf : (Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  have hsub : Ioo (-ε) ε ⊆ {t | p.IsRoot t} := by
    intro t ht
    apply hb
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  exact hinf ((p.finite_setOf_isRoot hp).subset hsub)

/-- Physical facet data extend to the generic points of the affine facet
hyperplanes. The continuation is forced by the polynomial numerator. -/
theorem physicalFacetData_extend (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (p : MvPolynomial (Fin m) ℝ) (hphys : HasPhysicalFacetData c p) :
    HasFactorizedFacetData c p := by
  classical
  intro I hI z hz hzero hreg
  obtain ⟨hIn, hIp, hInt⟩ := (mem_facets I).mp hI
  obtain ⟨a, haSum, haReg, haZero, haRest⟩ := exists_single_facet c hc I hInt
  let v : Fin m → ℝ := fun i => z i - a i
  have hv : ∑ i, v i = 0 := by
    change (∑ i, z i) = scale c at hz
    unfold v
    rw [Finset.sum_sub_distrib, hz, haSum, sub_self]
  have hvI : slope v I = 0 := by
    unfold slope v
    rw [Finset.sum_sub_distrib]
    unfold slack at haZero hzero
    linarith only [haZero, hzero]
  have hpI (t : ℝ) : slack c (linePoint a v t) I = 0 := by
    have hl : slack c (linePoint a v t) I = slack c a I + t * slope v I := by
      unfold slack linePoint slope
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hl, haZero, hvI, mul_zero, add_zero]
  have hp0 : linePoint a v 0 = a := by funext i; simp [linePoint]
  have hp1 : linePoint a v 1 = z := by
    funext i
    simp [linePoint, v]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ J ∈ (facets m).erase I, 0 < slack c (linePoint a v t) J := by
    rw [Filter.eventually_all_finset]
    intro J hJ
    obtain ⟨hJI, hJ⟩ := Finset.mem_erase.mp hJ
    obtain ⟨hJn, hJp, hJc⟩ := (mem_facets J).mp hJ
    have hT : Tendsto (fun t => slack c (linePoint a v t) J) (𝓝 0)
        (𝓝 (slack c (linePoint a v 0) J)) :=
      (continuous_slack_on_line c a v J).continuousAt.tendsto
    rw [hp0] at hT
    exact hT.eventually_const_lt (haRest J hJn hJp hJc hJI)
  let Q := restrictNumerator a v (p - canonicalNumerator c)
  have hQ : ∀ᶠ t in 𝓝 (0 : ℝ), Q.eval t = 0 := by
    filter_upwards [hev] with t ht
    let x := linePoint a v t
    have hxs : x ∈ slice c := linePoint_mem_slice c a v haSum hv t
    have hrest (J : Finset (Fin m)) (hJn : J.Nonempty) (hJp : J ≠ Finset.univ)
        (hJc : Interval J) (hJI : J ≠ I) : 0 < slack c x J :=
      ht J (Finset.mem_erase.mpr ⟨hJI, (mem_facets J).mpr ⟨hJn, hJp, hJc⟩⟩)
    have hxa : InRegion c x := by
      intro J hJn hJp hJc
      by_cases h : J = I
      · rw [h]; exact (hpI t).ge
      · exact (hrest J hJn hJp hJc h).le
    have H := hphys I hI x ⟨hxs, hxa⟩ (hpI t) ht
    have C := canonicalNumerator_hasFactorizedFacetData c I hI x hxs (hpI t)
      (fun U hn hs he => (other_subset_pos_of_single_facet c x I hxa hrest U hn hs.ne he).ne')
    have hprod : (∏ J ∈ (facets m).erase I, slack c x J) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun J hJ => (ht J hJ).ne'
    have hval := (div_left_inj' hprod).mp (H.trans C.symm)
    change (restrictNumerator a v (p - canonicalNumerator c)).eval t = 0
    rw [eval_restrictNumerator, map_sub, hval, sub_self]
  have hpEq := congrArg (fun q : Polynomial ℝ => q.eval 1) (polynomial_zero_of_eventually_eval_zero Q hQ)
  simp only [Q, Polynomial.eval_zero] at hpEq
  rw [eval_restrictNumerator, hp1, map_sub, sub_eq_zero] at hpEq
  rw [hpEq]
  exact canonicalNumerator_hasFactorizedFacetData c I hI z hz hzero hreg

/-- The normalized true-return amplitude is characterized on the positive
slice by physical facet residues, a fixed simple-pole denominator, and the
degree bound excluding polynomial contact contributions. -/
theorem multivariateCandidate_eq_return_of_physical_facets (hm : 2 ≤ m)
    (c : Finset (Fin m) → ℝ) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (p : MvPolynomial (Fin m) ℝ) (hdeg : p.totalDegree < (facets m).card)
    (hres : HasPhysicalFacetData c p)
    (y : Fin m → ℝ) (hy : ∑ i, y i = scale c) (hi : InInterior c y) :
    multivariateCandidate c p y =
      (MarkovScattering.planarReturn hm c y hc hy hi - 1) / scale c ^ (m - 1) :=
  multivariateCandidate_eq_normalized_return hm c hc p hdeg (physicalFacetData_extend c hc p hres) y hy hi

/-- The denominator-cleared tree numerator meets the physical residue
criterion, so the interior uniqueness characterization is inhabited. -/
theorem canonicalNumerator_hasPhysicalFacetData (c : Finset (Fin m) → ℝ) :
    HasPhysicalFacetData c (canonicalNumerator c) := by
  intro I hI z hz hI0 hrest
  apply canonicalNumerator_hasFactorizedFacetData c I hI z hz.1 hI0
  intro U hUn hUp hne
  apply (other_subset_pos_of_single_facet c z I hz.2 _ U hUn hUp.ne hne).ne'
  intro J hJn hJp hJc hJI
  exact hrest J (Finset.mem_erase.mpr ⟨hJI, (mem_facets J).mpr ⟨hJn, hJp, hJc⟩⟩)

/-- A complete existence statement for the admissible scalar rational class
on the positive slice. The uniqueness theorem concerns its value there. -/
theorem exists_admissible_normalized_return (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ∃ p : MvPolynomial (Fin m) ℝ,
      p.totalDegree < (facets m).card ∧ HasPhysicalFacetData c p ∧
        ∀ (y : Fin m → ℝ) (hy : ∑ i, y i = scale c) (hi : InInterior c y),
          multivariateCandidate c p y =
            (MarkovScattering.planarReturn hm c y hc hy hi - 1) / scale c ^ (m - 1) := by
  let p := canonicalNumerator c
  have hd : p.totalDegree < (facets m).card := (canonicalNumerator_admissible hm c).1
  have hp : HasPhysicalFacetData c p := canonicalNumerator_hasPhysicalFacetData c
  exact ⟨p, hd, hp, fun y hy hi =>
    multivariateCandidate_eq_return_of_physical_facets hm c hc p hd hp y hy hi⟩

private theorem list_prod_pos (l : List ℝ) (h : ∀ a ∈ l, 0 < a) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact mul_pos (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem rootOrderSum_pos {V : Type*} [DecidableEq V] (D : Finset V → ℝ) (S : Finset V)
    (h : ∀ A, A.Nonempty → A ⊂ S → 0 < D A) : 0 < MarkovScattering.rootOrderSum D S := by
  classical
  unfold MarkovScattering.rootOrderSum
  apply Finset.sum_pos
  · intro l hl
    rw [orderWeight_eq_prod]
    apply list_prod_pos
    intro a ha
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hn, hp⟩ := prefixSets_tail_proper hl hA
    exact inv_pos.mpr (h A hn hp)
  · exact ⟨S.toList, (MarkovScattering.mem_orders _ _).mpr ⟨S.nodup_toList, S.toList_toFinset⟩⟩

/-- Every relative-interior facet carries a strictly positive residue.
In particular the facet denominator is genuine, with no cancelled facet. -/
theorem physical_factorized_residue_pos (c : Finset (Fin m) → ℝ) {I : Finset (Fin m)}
    (hI : I ∈ facets m) (z : Fin m → ℝ) (hz : InRegion c z)
    (hrest : ∀ J ∈ (facets m).erase I, 0 < slack c z J) :
    0 < MarkovScattering.rootOrderSum (slack c z) I *
        MarkovScattering.rootOrderSum (contractedSlack (slack c z) I) (Finset.univ \ I) := by
  obtain ⟨hIn, hIp, _⟩ := (mem_facets I).mp hI
  have hother (J : Finset (Fin m)) (hJn : J.Nonempty) (hJp : J ≠ Finset.univ)
      (hJI : J ≠ I) : 0 < slack c z J := by
    apply other_subset_pos_of_single_facet c z I hz _ J hJn hJp hJI
    intro K hKn hKp hKc hKI
    exact hrest K (Finset.mem_erase.mpr ⟨hKI, (mem_facets K).mpr ⟨hKn, hKp, hKc⟩⟩)
  apply mul_pos
  · apply rootOrderSum_pos
    intro A hAn hA
    exact hother A hAn (Finset.ssubset_of_ssubset_of_subset hA (Finset.subset_univ _)).ne hA.ne
  · apply rootOrderSum_pos
    intro A hAn hA
    change 0 < slack c z (A ∪ I)
    apply hother
    · exact hIn.mono Finset.subset_union_right
    · intro hAll
      apply hA.ne
      apply Finset.Subset.antisymm hA.1
      intro x hx
      have hxI := (Finset.mem_sdiff.mp hx).2
      have hmem : x ∈ A ∪ I := by rw [hAll]; simp
      exact (Finset.mem_union.mp hmem).resolve_right hxI
    · intro he
      obtain ⟨x, hx⟩ := hAn
      have hxI := (Finset.mem_sdiff.mp (hA.1 hx)).2
      exact hxI (he ▸ Finset.mem_union_left _ hx)

/-- The common-denominator numerator has a nonzero residue on every
physical facet at each regular relative-interior point. -/
theorem canonical_residue_pos (c : Finset (Fin m) → ℝ) {I : Finset (Fin m)}
    (hI : I ∈ facets m) (z : Fin m → ℝ) (hz : z ∈ kinematicRegion c)
    (hzero : slack c z I = 0) (hrest : ∀ J ∈ (facets m).erase I, 0 < slack c z J) :
    0 < MvPolynomial.eval z (canonicalNumerator c) /
      (∏ J ∈ (facets m).erase I, slack c z J) := by
  rw [canonicalNumerator_hasPhysicalFacetData c I hI z hz hzero hrest]
  exact physical_factorized_residue_pos c hI z hz.2 hrest

end
end MarkovScattering.WordCanonicalUniqueness
