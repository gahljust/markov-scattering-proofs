import MarkovScattering.WordCanonicalUniquenessMultivariate

/-! # Existence of the canonical numerator and its algebraic facet data -/

namespace MarkovScattering.WordCanonicalUniqueness

open Polynomial WordGeometry WordPlanarTrees WordResidue Filter
open scoped Topology BigOperators

noncomputable section

variable {m : ℕ}

def polynomialSlack (c : Finset (Fin m) → ℝ) (I : Finset (Fin m)) :
    MvPolynomial (Fin m) ℝ :=
  (∑ i ∈ I, MvPolynomial.X i) - MvPolynomial.C (∑ J ∈ intervalTerms I, c J)

theorem eval_polynomialSlack (c : Finset (Fin m) → ℝ) (I : Finset (Fin m)) (y : Fin m → ℝ) :
    MvPolynomial.eval y (polynomialSlack c I) = slack c y I := by
  simp [polynomialSlack, slack]

private theorem polynomialSlack_degree (c : Finset (Fin m) → ℝ) (I : Finset (Fin m)) :
    (polynomialSlack c I).totalDegree ≤ 1 := by
  unfold polynomialSlack
  rw [sub_eq_add_neg, ← MvPolynomial.C_neg]
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · exact MvPolynomial.totalDegree_finsetSum_le fun i _ => by simp
  · rw [MvPolynomial.totalDegree_C]
    omega

/-- The denominator-cleared sum over the genuine ordered planar trees. -/
def canonicalNumerator (c : Finset (Fin m) → ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ T ∈ trees (Finset.univ : Finset (Fin m)),
    ∏ I ∈ facets m \ T.channels.toFinset, polynomialSlack c I

theorem canonicalNumerator_degree (c : Finset (Fin m) → ℝ) :
    (canonicalNumerator c).totalDegree ≤ (facets m).card - (m - 1) := by
  unfold canonicalNumerator
  apply MvPolynomial.totalDegree_finsetSum_le
  intro T hT
  have hordered := (mem_trees _ _).mp hT
  have hcard : T.channels.toFinset.card = m - 1 := by
    rw [List.toFinset_card_of_nodup (channels_nodup hordered), Tree.channels_length,
      hordered.junctions]
    simp
  rw [← hcard, ← Finset.card_sdiff_of_subset (tree_channels_subset hT)]
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _ ∈ facets m \ T.channels.toFinset, 1 :=
      Finset.sum_le_sum fun I _ => polynomialSlack_degree c I
    _ = _ := by simp

theorem canonicalNumerator_realizes_amplitude (c : Finset (Fin m) → ℝ) (z : Fin m → ℝ)
    (hn : ∀ I ∈ facets m, slack c z I ≠ 0) :
    multivariateCandidate c (canonicalNumerator c) z = amplitude (slack c z) Finset.univ := by
  unfold multivariateCandidate canonicalNumerator amplitude
  simp only [map_sum, map_prod, eval_polynomialSlack]
  rw [div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro T hT
  have hsub := tree_channels_subset hT
  have hordered := (mem_trees _ _).mp hT
  have hprod : (∏ I ∈ facets m \ T.channels.toFinset, slack c z I) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun I hI => hn I (Finset.mem_sdiff.mp hI).1
  rw [← Finset.prod_sdiff hsub (f := slack c z), div_mul_cancel_left₀ hprod _,
    diagramWeight_eq_prod, ← List.prod_toFinset _ (channels_nodup hordered),
    Finset.prod_inv_distrib]

/-- The constructed numerator realizes the factorization data at every
regular point of the facet hyperplanes of the slice, also outside the region. -/
theorem canonicalNumerator_hasFactorizedFacetData (c : Finset (Fin m) → ℝ) :
    HasFactorizedFacetData c (canonicalNumerator c) := by
  classical
  intro I hI z hz hzero hregular
  obtain ⟨hIn, hIp, _⟩ := (mem_facets I).mp hI
  have hp : I ⊂ (Finset.univ : Finset (Fin m)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hIp⟩
  obtain ⟨v, hv, hs⟩ := exists_transverse_direction ((mem_properSubsets I).mpr ⟨hIn, hIp⟩)
  let D (t : ℝ) := slack c (linePoint z v t)
  let f := 𝓝[≠] (0 : ℝ)
  haveI : NeBot f := inferInstanceAs (NeBot (𝓝[≠] (0 : ℝ)))
  have hz0 : linePoint z v 0 = z := by funext i; simp [linePoint]
  have hx (J : Finset (Fin m)) : Tendsto (fun t => D t J) f (𝓝 (slack c z J)) := by
    have h := (continuous_slack_on_line c z v J).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : f ≤ 𝓝 0)
    simpa only [hz0, D] using h
  have hne : ∀ᶠ t in f, t ≠ 0 := self_mem_nhdsWithin
  have hevI : ∀ᶠ t in f, D t I ≠ 0 := by
    filter_upwards [hne] with t ht
    change slack c (linePoint z v t) I ≠ 0
    rw [← eval_factor_eq_slack c z v I hs, eval_factor]
    have hr : root c z v I = 0 := by simp [root, hzero]
    rw [hr, sub_zero]
    exact mul_ne_zero hs ht
  let S : Finset (Finset (Fin m)) :=
    (properSubsets m).erase I
  have hevS : ∀ᶠ t in f, ∀ J ∈ S, D t J ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro J hJ
    obtain ⟨hne, hjp⟩ := Finset.mem_erase.mp hJ
    obtain ⟨hJn, hJp⟩ := (mem_properSubsets J).mp hjp
    exact (hx J).eventually_ne
      (hregular J hJn (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hJp⟩) hne)
  have heva : ∀ᶠ t in f, ∀ U, U ⊂ Finset.univ → U.Nonempty → D t U ≠ 0 := by
    filter_upwards [hevI, hevS] with t htI htS J hJp hJn
    by_cases he : J = I
    · simpa only [he] using htI
    · exact htS J (Finset.mem_erase.mpr ⟨he, (mem_properSubsets J).mpr ⟨hJn, hJp.ne⟩⟩)
  have htarget := tendsto_channel_mul_amplitude (f := f) D (slack c z)
    (interval_univ m) hIn hp hx hzero hregular
    (heva.mono (fun t ht => ⟨slack_additive c (linePoint z v t), ht⟩))
  have hN :
      Tendsto (fun t => MvPolynomial.eval (linePoint z v t) (canonicalNumerator c)) f
        (𝓝 (MvPolynomial.eval z (canonicalNumerator c))) := by
    have h := ((restrictNumerator z v (canonicalNumerator c)).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds : f ≤ 𝓝 0)
    simpa only [eval_restrictNumerator, hz0] using h
  have hden₀ : (∏ J ∈ (facets m).erase I, slack c z J) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro J hJ
    obtain ⟨hne, hmJ⟩ := Finset.mem_erase.mp hJ
    obtain ⟨hJn, hJp, _⟩ := (mem_facets J).mp hmJ
    exact hregular J hJn (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hJp⟩) hne
  have hR := hN.div (tendsto_finset_prod _ (fun J _ => hx J)) hden₀
  apply tendsto_nhds_unique _ htarget
  apply hR.congr'
  filter_upwards [heva] with t ht
  have hall (J : Finset (Fin m)) (hJ : J ∈ facets m) : D t J ≠ 0 := by
    obtain ⟨hJn, hJp, _⟩ := (mem_facets J).mp hJ
    exact ht J (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hJp⟩) hJn
  rw [← canonicalNumerator_realizes_amplitude c (linePoint z v t) hall]
  unfold multivariateCandidate
  change _ = D t I * (MvPolynomial.eval (linePoint z v t) (canonicalNumerator c) /
    ∏ J ∈ facets m, D t J)
  rw [← Finset.mul_prod_erase _ _ hI, ← mul_div_assoc, mul_div_mul_left _ _ (hall I hI)]
  rfl

/-- Existence together with uniqueness of the value on the slice. Different
ambient polynomial representatives can encode the same rational function. -/
theorem canonicalNumerator_admissible (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) :
    (canonicalNumerator c).totalDegree < (facets m).card ∧
      HasFactorizedFacetData c (canonicalNumerator c) := by
  refine ⟨?_, canonicalNumerator_hasFactorizedFacetData c⟩
  have hd := canonicalNumerator_degree c
  have hp := Finset.card_pos.mpr (facets_nonempty hm)
  omega

end
end MarkovScattering.WordCanonicalUniqueness
