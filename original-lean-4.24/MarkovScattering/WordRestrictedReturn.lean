import MarkovScattering.WordClassReturn

open scoped BigOperators Topology
open Filter

namespace MarkovScattering.WordResidue

open WordChain WordGeometry WordPlanarTrees

variable {m : ℕ}

/-- Relabel the gaps in the removed interval consecutively. -/
noncomputable def restrictedGap (J : Finset (Fin m)) : Fin J.card ↪o Fin m :=
  J.orderEmbOfFin rfl

/-- Restrict the original slacks to the consecutively relabelled interval. -/
noncomputable def restrictedDatum {K : Type*} (D : Finset (Fin m) → K) (J : Finset (Fin m))
    (A : Finset (Fin J.card)) : K :=
  D (A.map (restrictedGap J).toEmbedding)

/-- The interval mass, which is the scale of the lower restricted chain. -/
noncomputable def restrictedScale (c : Finset (Fin m) → ℝ) (J : Finset (Fin m)) : ℝ :=
  ∑ I ∈ intervalTerms J, c I

private theorem restrictedGap_map_subset (J : Finset (Fin m)) (A : Finset (Fin J.card)) :
    A.map (restrictedGap J).toEmbedding ⊆ J := by
  intro i hi
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
  exact J.orderEmbOfFin_mem rfl a

private theorem restrictedGap_map_univ (J : Finset (Fin m)) :
    Finset.univ.map (restrictedGap J).toEmbedding = J :=
  J.map_orderEmbOfFin_univ rfl

private theorem restrictedGap_map_proper (J : Finset (Fin m)) {A : Finset (Fin J.card)}
    (hA : A ≠ Finset.univ) : A.map (restrictedGap J).toEmbedding ⊂ J := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨restrictedGap_map_subset J A, ?_⟩
  intro h
  exact hA (Finset.map_injective _ (h.trans (restrictedGap_map_univ J).symm))

theorem restrictedDatum_additive {K : Type*} [Field K] (D : Finset (Fin m) → K)
    (J : Finset (Fin m)) (hAdd : AdditiveOn (lineGraph m) D J) :
    AdditiveOn (lineGraph J.card) (restrictedDatum D J) Finset.univ := by
  intro A B _ h
  unfold restrictedDatum
  rw [Finset.map_union]
  apply hAdd (Finset.union_subset (restrictedGap_map_subset J A) (restrictedGap_map_subset J B))
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hj
    have hba := (restrictedGap J).toEmbedding.injective he
    exact Finset.disjoint_left.mp h.1 (hba.symm ▸ ha) hb
  · intro a ha b hb hAdj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
    exact h.2 i hi j hj (ordered_embedding_reflects_adj (restrictedGap J) hAdj)

theorem restrictedScale_pos (c : Finset (Fin m) → ℝ)
    (J : Finset (Fin m)) (hI : Interval J) (hK : 2 ≤ J.card)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) : 0 < restrictedScale c J := by
  unfold restrictedScale
  apply Finset.sum_pos
  · intro I hI
    exact hc I ((mem_intervalTerms _ _).mpr ⟨Finset.subset_univ _, ((mem_intervalTerms _ _).mp hI).2⟩)
  · exact ⟨J, (mem_intervalTerms _ _).mpr ⟨Finset.Subset.refl _, hK, hI⟩⟩

/-- The restricted lower chain has strictly positive proper slacks at an interior
point of the selected facet. -/
theorem restricted_positiveSlacks (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (J : Finset (Fin m)) (hI : Interval J) (hK : 2 ≤ J.card)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hR : InRegion c y)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I) :
    PositiveSlacks (restrictedDatum (slack c y) J) (restrictedScale c J) := by
  refine ⟨restrictedScale_pos c J hI hK hc, ?_⟩
  intro A hA hproper
  have hP := restrictedGap_map_proper J hproper
  exact other_subset_pos_of_single_facet c y J hR hRest _ hA.map
    (Finset.ssubset_of_ssubset_of_subset hP (Finset.subset_univ _)).ne hP.ne

theorem restrictedDatum_upper (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (J : Finset (Fin m))
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hR : InRegion c y) (hZero : slack c y J = 0) (A : Finset (Fin J.card)) :
    restrictedDatum (slack c y) J A ≤ restrictedScale c J := by
  unfold restrictedDatum slack
  have hSum : ∑ a ∈ J, y a = restrictedScale c J := sub_eq_zero.mp hZero
  have hy (a : Fin m) : 0 ≤ y a := by
    simpa using hR {a} (Finset.singleton_nonempty _) (singleton_proper hm _) (interval_singleton _)
  have hNonneg : 0 ≤ ∑ I ∈ intervalTerms (A.map (restrictedGap J).toEmbedding), c I :=
    Finset.sum_nonneg fun I hI => (hc I ((mem_intervalTerms _ _).mpr
      ⟨Finset.subset_univ _, ((mem_intervalTerms _ _).mp hI).2⟩)).le
  calc
    _ ≤ ∑ a ∈ A.map (restrictedGap J).toEmbedding, y a := sub_le_self _ hNonneg
    _ ≤ ∑ a ∈ J, y a :=
      Finset.sum_le_sum_of_subset_of_nonneg (restrictedGap_map_subset J A) (fun a _ _ => hy a)
    _ = restrictedScale c J := hSum

/-- The trace return of the lower chain made only from gaps of the channel, with
its own scale set by the fixed interval weights contained in that channel. -/
noncomputable def restrictedTraceReturn (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (J : Finset (Fin m)) (hI : Interval J) (hK : 2 ≤ J.card)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hR : InRegion c y)
    (hZero : slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I) : ℝ :=
  wordTraceReturn (by omega) (restrictedDatum (slack c y) J) (restrictedScale c J)
    (restricted_positiveSlacks c y J hI hK hc hR hRest)
    (fun A _ _ => restrictedDatum_upper c y hm J hc hR hZero A)

/-- The channel-restricted trace return computes its lower scalar amplitude. -/
theorem restrictedTraceReturn_eq_amplitude (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (J : Finset (Fin m)) (hI : Interval J) (hK : 2 ≤ J.card)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hR : InRegion c y)
    (hZero : slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I) :
    restrictedTraceReturn c y hm J hI hK hc hR hZero hRest =
      1 + restrictedScale c J ^ (J.card - 1) * amplitude (slack c y) J := by
  unfold restrictedTraceReturn
  rw [wordTraceReturn_eq hK]
  have hRoot : rootOrderSum (restrictedDatum (slack c y) J) Finset.univ =
      rootOrderSum (slack c y) J := by
    have h := rootOrderSum_map (restrictedGap J).toEmbedding (slack c y) Finset.univ
    rw [restrictedGap_map_univ] at h
    exact h.symm
  rw [hRoot, rootOrderSum_eq_amplitude _ J hI ((slack_additive c y).mono (Finset.subset_univ _))]
  intro S hp hn
  exact (other_subset_pos_of_single_facet c y J hR hRest S hn
    (Finset.ssubset_of_ssubset_of_subset hp (Finset.subset_univ _)).ne hp.ne).ne'

/-- For an actual kinematic point of a single facet, the closed-class return
uses the fixed full scale and keeps all original transitions between descendants. -/
noncomputable def facetClassTraceReturn (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∑ a, y a = scale c) (hR : InRegion c y)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (hZero : slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I) : ℝ :=
  classTraceReturn _ _ (scale_pos c hm hc) u hu hJ hZero
    ((kernel_nonneg_iff_region c y hm hc hsum).mpr hR)
    (other_subset_pos_of_single_facet c y J hR hRest)

theorem facetClassTraceReturn_eq_amplitude (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∑ a, y a = scale c) (hR : InRegion c y)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (hI : Interval J) (hZero : slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I)
    (hK : 2 ≤ (outside J).card) :
    facetClassTraceReturn c y hm hc hsum hR u hu hJ hZero hRest =
      1 + scale c ^ ((outside J).card - 1) * amplitude (contractedDatum (slack c y) J) Finset.univ :=
  classTraceReturn_eq_contracted_amplitude _ _ _ u hu hJ hI hZero _ _ (slack_additive c y) hK

/-- The normalized lower restricted return equals its triangle convention when
the channel contains a single gap. -/
noncomputable def restrictedReturnFactor (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (J : Finset (Fin m)) (hI : Interval J)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hR : InRegion c y)
    (hZero : slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I) : ℝ :=
  if hK : 2 ≤ J.card then
    (restrictedTraceReturn c y hm J hI hK hc hR hZero hRest - 1) /
      restrictedScale c J ^ (J.card - 1)
  else 1

/-- The normalized lower contracted return uses the original scale. A contracted
triangle contributes 1 by its empty-propagator convention. -/
noncomputable def contractedReturnFactor (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∑ a, y a = scale c) (hR : InRegion c y)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (hZero : slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I) : ℝ :=
  if 2 ≤ (outside J).card then
    (facetClassTraceReturn c y hm hc hsum hR u hu hJ hZero hRest - 1) /
      scale c ^ ((outside J).card - 1)
  else 1

theorem restrictedReturnFactor_eq_amplitude (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (J : Finset (Fin m)) (hI : Interval J)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hR : InRegion c y)
    (hZero : slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I) :
    restrictedReturnFactor c y hm J hI hc hR hZero hRest = amplitude (slack c y) J := by
  unfold restrictedReturnFactor
  split_ifs with hK
  · rw [restrictedTraceReturn_eq_amplitude, add_comm 1, add_sub_cancel_right,
      mul_comm (restrictedScale c J ^ (J.card - 1)),
      mul_div_cancel_right₀ _ (pow_ne_zero _ (restrictedScale_pos c J hI hK hc).ne')]
  · exact (amplitude_eq_one_of_card_le_one _ (by omega)).symm

theorem contractedReturnFactor_eq_amplitude (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hm : 2 ≤ m) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∑ a, y a = scale c) (hR : InRegion c y)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (hI : Interval J) (hZero : slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I) :
    contractedReturnFactor c y hm hc hsum hR u hu hJ hZero hRest =
      amplitude (contractedDatum (slack c y) J) Finset.univ := by
  unfold contractedReturnFactor
  split_ifs with hK
  · rw [facetClassTraceReturn_eq_amplitude c y hm hc hsum hR u hu hJ hI hZero hRest hK, add_comm 1,
      add_sub_cancel_right, mul_comm (scale c ^ ((outside J).card - 1)),
      mul_div_cancel_right₀ _ (pow_ne_zero _ (scale_pos c hm hc).ne')]
  · exact (amplitude_eq_one_of_card_le_one _ (by simpa using (show (outside J).card ≤ 1 by omega))).symm

/-- On a single facet the normalized residue factors into the lower trace returns,
with each lower triangle interpreted as its empty product. -/
theorem tendsto_facet_mul_normalized_return_lowerReturns {A : Type*} {f : Filter A}
    (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : A → Fin m → ℝ) (y₀ : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∀ a, ∑ i, y a i = scale c) (hi : ∀ a, InInterior c (y a))
    (hsum₀ : ∑ i, y₀ i = scale c) (hY : ∀ i, Tendsto (fun a => y a i) f (𝓝 (y₀ i)))
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J.Nonempty)
    (hProper : J ≠ Finset.univ) (hI : Interval J)
    (hZero : slack c y₀ J = 0) (hR : InRegion c y₀)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y₀ I) :
    Tendsto (fun a => slack c (y a) J *
      ((planarReturn hm c (y a) hc (hsum a) (hi a) - 1) / scale c ^ (m - 1))) f
      (𝓝 (restrictedReturnFactor c y₀ hm J hI hc hR hZero hRest *
        contractedReturnFactor c y₀ hm hc hsum₀ hR u hu hProper hZero hRest)) := by
  rw [restrictedReturnFactor_eq_amplitude,
    contractedReturnFactor_eq_amplitude c y₀ hm hc hsum₀ hR u hu hProper hI hZero hRest]
  exact tendsto_facet_mul_normalized_return_lowerAmplitudes hm c y y₀ hc hsum hi hY
    hJ hProper hI hZero hR hRest

end MarkovScattering.WordResidue
