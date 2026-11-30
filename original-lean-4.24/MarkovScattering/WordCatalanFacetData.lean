import MarkovScattering.WordCatalanFacetProduct

open scoped BigOperators

namespace MarkovScattering.WordGeometry

open WordPlanarTrees WordResidue

variable {m : ℕ}

/-- The original intervals remain intervals in the order on any retained set of gaps. -/
theorem retained_interval (B : Finset (Fin m)) {I : Finset (Fin m)} (hI : Interval I) :
    Interval (retained B I) := by
  intro a ha b hb x hax hxb
  exact mem_retained.mpr (hI _ (mem_retained.mp ha) _ (mem_retained.mp hb)
    _ ((gapEmbedding B).monotone hax) ((gapEmbedding B).monotone hxb))

private theorem interval_map_of_interval (B : Finset (Fin m)) (hB : Interval B)
    {A : Finset (Fin B.card)} (hA : Interval A) :
    Interval (A.map (gapEmbedding B).toEmbedding) := by
  intro a ha b hb x hax hxb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
  have hxB := hB _ (gapEmbedding_mem B i) _ (gapEmbedding_mem B j) x hax hxb
  obtain ⟨k,rfl⟩ := exists_gapEmbedding_preimage hxB
  exact Finset.mem_map.mpr ⟨k,hA i hi j hj k ((gapEmbedding B).le_iff_le.mp hax)
    ((gapEmbedding B).le_iff_le.mp hxb),rfl⟩

private theorem intervalTerms_map (B : Finset (Fin m)) (hB : Interval B)
    (A : Finset (Fin B.card)) :
    intervalTerms (A.map (gapEmbedding B).toEmbedding) =
      (intervalTerms A).map (Finset.mapEmbedding (gapEmbedding B).toEmbedding).toEmbedding := by
  ext I
  rw [mem_intervalTerms, Finset.mem_map]
  constructor
  · rintro ⟨hs,hCard,hInt⟩
    have hIB : I ⊆ B := hs.trans (gapEmbedding_map_subset _ _)
    have he : (retained B I).map (gapEmbedding B).toEmbedding = I :=
      (retained_map B I).trans (Finset.inter_eq_left.mpr hIB)
    refine ⟨retained B I, (mem_intervalTerms _ _).mpr ⟨?_, ?_, retained_interval B hInt⟩, he⟩
    · exact Finset.map_subset_map.mp (he.symm ▸ hs)
    · have hCardEq := congrArg Finset.card he
      rw [Finset.card_map] at hCardEq
      exact hCardEq.symm ▸ hCard
  · rintro ⟨K,hK,rfl⟩
    obtain ⟨hs,hCard,hInt⟩ := (mem_intervalTerms _ _).mp hK
    refine ⟨Finset.map_subset_map.mpr hs, ?_, interval_map_of_interval B hB hInt⟩
    change 2 ≤ (K.map (gapEmbedding B).toEmbedding).card
    simpa only [Finset.card_map] using hCard

/-- The fixed positive interval weights restricted to the selected channel. -/
noncomputable def innerWeights (c : Finset (Fin m) → ℝ) (J : Finset (Fin m))
    (A : Finset (Fin J.card)) : ℝ :=
  c (A.map (gapEmbedding J).toEmbedding)

theorem innerWeights_pos (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (J : Finset (Fin m)) (hJ : Interval J)
    (A : Finset (Fin J.card)) (hA : A ∈ intervalTerms Finset.univ) : 0 < innerWeights c J A := by
  obtain ⟨_,hCard,hInt⟩ := (mem_intervalTerms _ _).mp hA
  apply hc _ ((mem_intervalTerms _ _).mpr ⟨Finset.subset_univ _, ?_, interval_map_of_interval J hJ hInt⟩)
  simpa only [Finset.card_map] using hCard

private theorem containedMass_map_eq (c : Finset (Fin m) → ℝ)
    (J : Finset (Fin m)) (hJ : Interval J) (A : Finset (Fin J.card)) :
    containedMass c (A.map (gapEmbedding J).toEmbedding) =
      containedMass (innerWeights c J) A := by
  unfold containedMass
  rw [intervalTerms_map J hJ, Finset.sum_map]
  rfl

theorem innerWeights_scale (c : Finset (Fin m) → ℝ) (J : Finset (Fin m)) (hJ : Interval J) :
    scale (innerWeights c J) = containedMass c J := by
  have h := containedMass_map_eq c J hJ Finset.univ
  rw [gapEmbedding_map_univ] at h
  exact h.symm

theorem innerChannelRegion_eq_kinematicRegion (c : Finset (Fin m) → ℝ)
    (J : Finset (Fin m)) (hJ : Interval J) :
    innerChannelRegion c J = kinematicRegion (innerWeights c J) := by
  ext x
  constructor
  · intro hx
    refine ⟨(mem_slice _ _).mpr (hx.1.trans (innerWeights_scale c J hJ).symm), ?_⟩
    intro A _ _ _
    have h := hx.2 A
    rw [containedMass_map_eq c J hJ] at h
    exact sub_nonneg.mpr h
  · intro hx
    refine ⟨((mem_slice _ _).mp hx.1).trans (innerWeights_scale c J hJ), ?_⟩
    intro A
    rw [containedMass_map_eq c J hJ]
    exact sub_nonneg.mp (region_slack_nonneg_all _ hx A)

/-- The restricted lower slack from the residue equals the slack of the
geometrically restricted positive interval datum. -/
theorem restrictedDatum_eq_innerSlack (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (J : Finset (Fin m)) (hJ : Interval J) :
    restrictedDatum (slack c y) J = slack (innerWeights c J) (pullCoordinates J y) := by
  funext A
  change ((∑ a ∈ A.map (gapEmbedding J).toEmbedding, y a) -
      containedMass c (A.map (gapEmbedding J).toEmbedding)) =
    ((∑ i ∈ A, pullCoordinates J y i) - containedMass (innerWeights c J) A)
  rw [sum_pullCoordinates, containedMass_map_eq c J hJ]

private theorem retained_outside_subset_iff (J I : Finset (Fin m))
    (A : Finset (Fin (outside J).card)) :
    retained (outside J) I ⊆ A ↔ I ⊆ J ∪ A.map (gapEmbedding (outside J)).toEmbedding := by
  constructor
  · intro h a ha
    by_cases hJ : a ∈ J
    · exact Finset.mem_union_left _ hJ
    · have hOut : a ∈ outside J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hJ⟩
      obtain ⟨i,hi⟩ := exists_gapEmbedding_preimage hOut
      have hRet : i ∈ retained (outside J) I := mem_retained.mpr (hi.symm ▸ ha)
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,h hRet,hi⟩)
  · intro h i hi
    have hie := mem_retained.mp hi
    rcases Finset.mem_union.mp (h hie) with hj | ha
    · exact ((Finset.mem_sdiff.mp (gapEmbedding_mem (outside J) i)).2 hj).elim
    · obtain ⟨j,hj,he⟩ := Finset.mem_map.mp ha
      exact (gapEmbedding (outside J)).injective he ▸ hj

private theorem retained_outside_empty_iff (J I : Finset (Fin m)) :
    retained (outside J) I = ∅ ↔ I ⊆ J := by
  rw [← Finset.subset_empty, retained_outside_subset_iff, Finset.map_empty, Finset.union_empty]

/-- Contract an interval by deleting the channel gaps. Coefficients with the
same contracted interval add. Singleton weights are kept for the coordinate
translation, although they do not index propagators. -/
noncomputable def outerWeights (c : Finset (Fin m) → ℝ) (J : Finset (Fin m))
    (A : Finset (Fin (outside J).card)) : ℝ :=
  ∑ I ∈ (intervalTerms Finset.univ).filter (fun I => retained (outside J) I = A), c I

private theorem containedMass_indicator (c : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    containedMass c S = ∑ I ∈ intervalTerms Finset.univ, if I ⊆ S then c I else 0 := by
  have he : intervalTerms S = (intervalTerms Finset.univ).filter (· ⊆ S) := by
    ext I
    simp only [mem_intervalTerms, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  rw [containedMass, he, Finset.sum_filter]

/-- Contained mass on the union splits into the inner mass, the singleton
translations, and the contracted nonsingleton interval terms. -/
theorem containedMass_union_contraction (c : Finset (Fin m) → ℝ)
    (J : Finset (Fin m)) (A : Finset (Fin (outside J).card)) :
    containedMass c (J ∪ A.map (gapEmbedding (outside J)).toEmbedding) =
      containedMass c J + (∑ i ∈ A, outerWeights c J {i}) +
        ∑ B ∈ intervalTerms A, outerWeights c J B := by
  classical
  have hS : (∑ i ∈ A, outerWeights c J {i}) =
      ∑ I ∈ intervalTerms Finset.univ, ∑ i ∈ A,
        if retained (outside J) I = {i} then c I else 0 := by
    simp_rw [outerWeights, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hL : (∑ B ∈ intervalTerms A, outerWeights c J B) =
      ∑ I ∈ intervalTerms Finset.univ,
        if retained (outside J) I ∈ intervalTerms A then c I else 0 := by
    simp_rw [outerWeights, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq]
  rw [containedMass_indicator c (J ∪ A.map (gapEmbedding (outside J)).toEmbedding),
    containedMass_indicator c J, hS, hL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  simp only [← retained_outside_subset_iff J I A, ← retained_outside_empty_iff J I]
  let B := retained (outside J) I
  change (if B ⊆ A then c I else 0) =
    (if B = ∅ then c I else 0) + (∑ i ∈ A, if B = {i} then c I else 0) +
      (if B ∈ intervalTerms A then c I else 0)
  by_cases hEmpty : B = ∅
  · have hNot : (∅ : Finset (Fin (outside J).card)) ∉ intervalTerms A := by
      simp [mem_intervalTerms]
    have hSingle : (∑ i ∈ A, if B = {i} then c I else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      intro he
      have hn : i ∈ B := he.symm ▸ Finset.mem_singleton_self i
      rw [hEmpty] at hn
      exact Finset.notMem_empty _ hn
    rw [hSingle]
    simp [hEmpty,hNot]
  · by_cases hOne : B.card = 1
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hOne
      have hNot : ({a} : Finset (Fin (outside J).card)) ∉ intervalTerms A := by
        simp [mem_intervalTerms]
      simp [ha,hNot,Finset.singleton_subset_iff,Finset.sum_ite_eq]
    · have hCard : 2 ≤ B.card := by
        have hPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        omega
      have hTerms : B ∈ intervalTerms A ↔ B ⊆ A := by
        have hInt : Interval B := retained_interval (outside J) ((mem_intervalTerms _ _).mp hI).2.2
        exact (mem_intervalTerms _ _).trans (by simp [hCard,hInt])
      have hSingle : (∑ i ∈ A, if B = {i} then c I else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply if_neg
        intro he
        apply hOne
        rw [he,Finset.card_singleton]
      simp [hEmpty,hTerms,hSingle]

/-- The actual outer adjacent coordinates subtract all interval weights that
collapse onto a single surviving gap. -/
noncomputable def outerCoordinates (c : Finset (Fin m) → ℝ) (J : Finset (Fin m))
    (x : Fin (outside J).card → ℝ) (i : Fin (outside J).card) : ℝ :=
  x i - outerWeights c J {i}

private theorem outerSlack_translation (c : Finset (Fin m) → ℝ)
    (J : Finset (Fin m)) (x : Fin (outside J).card → ℝ) (A : Finset (Fin (outside J).card)) :
    slack (outerWeights c J) (outerCoordinates c J x) A =
      (∑ i ∈ A, x i) -
        (containedMass c (J ∪ A.map (gapEmbedding (outside J)).toEmbedding) - containedMass c J) := by
  unfold slack outerCoordinates
  rw [Finset.sum_sub_distrib, containedMass_union_contraction]
  ring

/-- The outer slack governing the class return and residue is the ordinary
slack of the contracted positive interval datum at the translated coordinates. -/
theorem contractedDatum_eq_outerSlack (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (J : Finset (Fin m)) (hZero : slack c y J = 0) :
    contractedDatum (slack c y) J =
      slack (outerWeights c J) (outerCoordinates c J (pullCoordinates (outside J) y)) := by
  funext A
  rw [outerSlack_translation,sum_pullCoordinates]
  change slack c y (A.map (gapEmbedding (outside J)).toEmbedding ∪ J) = _
  rw [Finset.union_comm _ J]
  have hDis : Disjoint J (A.map (gapEmbedding (outside J)).toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro a ha hj
    exact (Finset.mem_sdiff.mp (gapEmbedding_map_subset _ _ hj)).2 ha
  unfold slack
  rw [Finset.sum_union hDis, sub_eq_zero.mp hZero]
  unfold containedMass
  ring

/-- Every contracted nonsingleton interval still has a positive fixed weight;
it is the image of the original interval spanned by its first and last gaps. -/
theorem outerWeights_pos (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (J : Finset (Fin m)) (A : Finset (Fin (outside J).card)) (hA : A ∈ intervalTerms Finset.univ) :
    0 < outerWeights c J A := by
  obtain ⟨_,hCard,hInt⟩ := (mem_intervalTerms _ _).mp hA
  have hN : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hN
  let b := A.max' hN
  let e := gapEmbedding (outside J)
  let I := Finset.univ.filter (fun i : Fin m => e a ≤ i ∧ i ≤ e b)
  have hRet : retained (outside J) I = A := by
    ext i
    rw [mem_retained]
    change e i ∈ I ↔ i ∈ A
    simp only [I,Finset.mem_filter,Finset.mem_univ,true_and,e.le_iff_le]
    constructor
    · intro h
      exact hInt _ (A.min'_mem hN) _ (A.max'_mem hN) _ h.1 h.2
    · intro hi
      exact ⟨Finset.min'_le _ _ hi,Finset.le_max' _ _ hi⟩
  have hIncl : A.map e.toEmbedding ⊆ I := by
    rw [← hRet]
    exact (retained_map _ _).le.trans Finset.inter_subset_left
  have hCardI : 2 ≤ I.card := by
    have h := Finset.card_le_card hIncl
    rw [Finset.card_map] at h
    exact hCard.trans h
  have hInterval : Interval I := by
    intro u hu v hv x hux hxv
    have hU := (Finset.mem_filter.mp hu).2.1
    have hV := (Finset.mem_filter.mp hv).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU.trans hux,hxv.trans hV⟩
  unfold outerWeights
  apply Finset.sum_pos (fun j hj => hc j (Finset.mem_filter.mp hj).1)
  exact ⟨I,Finset.mem_filter.mpr ⟨(mem_intervalTerms _ _).mpr
    ⟨Finset.subset_univ _,hCardI,hInterval⟩,hRet⟩⟩

theorem mem_outerChannelRegion_iff (c : Finset (Fin m) → ℝ)
    (J : Finset (Fin m)) (x : Fin (outside J).card → ℝ) :
    x ∈ outerChannelRegion c J ↔
      outerCoordinates c J x ∈ kinematicRegion (outerWeights c J) := by
  have hFull : slack (outerWeights c J) (outerCoordinates c J x) Finset.univ =
      (∑ i, x i) - (scale c - containedMass c J) := by
    have hUnion : J ∪ outside J = Finset.univ := by
      exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [outerSlack_translation,gapEmbedding_map_univ,hUnion]
    rfl
  constructor
  · intro hx
    refine ⟨(mem_slice _ _).mpr (sub_eq_zero.mp (hFull.trans (sub_eq_zero.mpr hx.1))),?_⟩
    intro A _ _ _
    rw [outerSlack_translation]
    exact sub_nonneg.mpr (hx.2 A)
  · intro hx
    refine ⟨sub_eq_zero.mp (hFull.symm.trans (slack_full _ _ ((mem_slice _ _).mp hx.1))),?_⟩
    intro A
    have h := region_slack_nonneg_all _ hx A
    rw [outerSlack_translation] at h
    exact sub_nonneg.mp h

/-- The facet chart splits the channel coordinates and translates the
surviving coordinates by the collapsed singleton weights. -/
noncomputable def facetCoordinates (c : Finset (Fin m) → ℝ) (J : Finset (Fin m)) :
    (Fin m → ℝ) ≃ᵃ[ℝ] ((Fin J.card → ℝ) × (Fin (outside J).card → ℝ)) :=
  (splitCoordinates J).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ _ (0,fun i => -outerWeights c J {i}))

@[simp] theorem facetCoordinates_apply (c : Finset (Fin m) → ℝ) (J : Finset (Fin m))
    (y : Fin m → ℝ) : facetCoordinates c J y =
      (pullCoordinates J y,outerCoordinates c J (pullCoordinates (outside J) y)) := by
  apply Prod.ext
  · change (0 : Fin J.card → ℝ) + pullCoordinates J y = pullCoordinates J y
    exact zero_add _
  · funext i
    change -outerWeights c J {i} + pullCoordinates (outside J) y i =
      pullCoordinates (outside J) y i - outerWeights c J {i}
    ring

/-- An actual facet is affinely the product of the two positive interval
polytopes used in the channel factorization. This includes a single-point
factor when one of the polygons is a triangle. -/
theorem facetCoordinates_image_product (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 ≤ c I) (J : Finset (Fin m)) (hJ : Interval J) :
    facetCoordinates c J '' intervalFace c J =
      kinematicRegion (innerWeights c J) ×ˢ kinematicRegion (outerWeights c J) := by
  have hMem (y : Fin m → ℝ) : y ∈ intervalFace c J ↔
      facetCoordinates c J y ∈
        kinematicRegion (innerWeights c J) ×ˢ kinematicRegion (outerWeights c J) := by
    rw [mem_intervalFace_iff_split c hc J y, facetCoordinates_apply, splitCoordinates_apply,
      Set.mem_prod, Set.mem_prod, innerChannelRegion_eq_kinematicRegion c J hJ,
      mem_outerChannelRegion_iff]
  ext p
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hMem y).mp hy
  · intro hp
    obtain ⟨y,rfl⟩ := (facetCoordinates c J).surjective p
    exact ⟨y,(hMem y).mpr hp,rfl⟩

end MarkovScattering.WordGeometry
