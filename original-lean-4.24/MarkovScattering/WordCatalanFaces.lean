import MarkovScattering.WordCatalanVertices

open scoped BigOperators

namespace MarkovScattering.WordPlanarTrees

open WordGeometry

variable {m : ℕ}

/-- A tubing consists of mutually compatible proper nonempty intervals. -/
def IsTubing (F : Finset (Finset (Fin m))) : Prop :=
  (∀ I ∈ F, I.Nonempty ∧ I ≠ Finset.univ ∧ Interval I) ∧
    ∀ A ∈ F, ∀ B ∈ F, Compatible A B

/-- The ordered type of tubings of the path. -/
abbrev Tubing (m : ℕ) := {F : Finset (Finset (Fin m)) // IsTubing F}

/-- Allow an interval to allocate mass at a gap only if every tube containing
that gap contains the whole interval. -/
noncomputable def allowedGaps (F : Finset (Finset (Fin m))) (I : Finset (Fin m)) :
    Finset (Fin m) := by
  classical
  exact I.filter fun a => ∀ J ∈ F, a ∈ J → I ⊆ J

private theorem mem_allowedGaps {F : Finset (Finset (Fin m))} {I : Finset (Fin m)} {a : Fin m} :
    a ∈ allowedGaps F I ↔ a ∈ I ∧ ∀ J ∈ F, a ∈ J → I ⊆ J := by
  classical
  simp [allowedGaps]

private theorem allowedGaps_valid {F : Finset (Finset (Fin m))} (hF : IsTubing F)
    (I : Finset (Fin m)) (hI : I ∈ intervalTerms Finset.univ) :
    allowedGaps F I ⊆ I ∧ (allowedGaps F I).Nonempty := by
  refine ⟨fun a ha => (mem_allowedGaps.mp ha).1, ?_⟩
  obtain ⟨T,hT,hSub⟩ := exists_tree_extending_tubes Finset.univ (interval_univ m) F
    (fun J hJ => ⟨(hF.1 J hJ).1,Finset.subset_univ _,(hF.1 J hJ).2.2⟩) hF.2
  obtain ⟨hI',hCard,hInt⟩ := (mem_intervalTerms _ _).mp hI
  obtain ⟨a,ha,hp⟩ := hT.pivot_exists hInt (Finset.card_pos.mp (by omega)) hI'
  exact ⟨a, mem_allowedGaps.mpr ⟨ha, fun J hJ haJ =>
    (hT.pivot_mem_subtree_iff (interval_univ m) hInt hI' hp (hSub hJ)).mp haJ⟩⟩

/-- Uniformly allocate every fixed interval weight on its admissible gaps. -/
noncomputable def tubingPoint (c : Finset (Fin m) → ℝ) (F : Finset (Finset (Fin m))) :
    Fin m → ℝ :=
  allocatedCoordinates c (allowedGaps F)

theorem tubingPoint_slack_tube (c : Finset (Fin m) → ℝ)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) {J : Finset (Fin m)} (hJ : J ∈ F) :
    slack c (tubingPoint c F) J = 0 := by
  apply slack_allocated_zero c (allowedGaps F) (allowedGaps_valid hF) J
  intro I _ hNo
  apply Finset.disjoint_left.mpr
  intro a haJ ha
  exact hNo ((mem_allowedGaps.mp ha).2 J hJ haJ)

private theorem exists_gap_in_interval_outside_tubes {S : Finset (Fin m)}
    (hS : Interval S) (hn : S.Nonempty) (G : Finset (Finset (Fin m)))
    (hG : ∀ I ∈ G, (I ∩ S).Nonempty ∧ ¬ S ⊆ I)
    (hComp : ∀ A ∈ G, ∀ B ∈ G, Compatible A B) :
    ∃ a ∈ S, ∀ I ∈ G, a ∉ I := by
  by_cases hNonempty : G.Nonempty
  · obtain ⟨J,hJ,hMax⟩ := G.exists_max_image Finset.card hNonempty
    have hSub : J ∩ S ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_right, fun he => (hG J hJ).2 (he ▸ Finset.inter_subset_left)⟩
    obtain ⟨a,ha,b,hb,hAdj⟩ :=
      exists_adjacent_crossing hS (hG J hJ).1 hSub
    obtain ⟨hbS,hbInter⟩ := Finset.mem_sdiff.mp hb
    have haJ := (Finset.mem_inter.mp ha).1
    have hbNot : b ∉ J := fun hbJ => hbInter (Finset.mem_inter.mpr ⟨hbJ,hbS⟩)
    refine ⟨b,hbS,?_⟩
    intro I hI hbI
    rcases hComp J hJ I hI with hJI | hIJ | hSep
    · have hStrict : J ⊂ I := Finset.ssubset_iff_subset_ne.mpr
        ⟨hJI, fun he => hbNot (he.symm ▸ hbI)⟩
      exact (not_lt_of_ge (hMax I hI)) (Finset.card_lt_card hStrict)
    · exact hbNot (hIJ hbI)
    · exact hSep.2 a haJ b hbI hAdj
  · obtain ⟨a,ha⟩ := hn
    exact ⟨a,ha,fun I hI => (hNonempty ⟨I,hI⟩).elim⟩

/-- The full gap set is compatible with every tube in a tubing. -/
theorem completed_compatible {F : Finset (Finset (Fin m))} (hF : IsTubing F)
    (I : Finset (Fin m)) (hI : I ∈ insert Finset.univ F)
    (J : Finset (Fin m)) (hJ : J ∈ insert Finset.univ F) : Compatible I J := by
  rcases Finset.mem_insert.mp hI with hI | hI
  · exact Or.inr (Or.inl (hI.symm ▸ Finset.subset_univ _))
  · rcases Finset.mem_insert.mp hJ with hJ | hJ
    · exact Or.inl (hJ.symm ▸ Finset.subset_univ _)
    · exact hF.2 I hI J hJ

/-- Every proper interval outside a tubing has positive slack at its allocation
point. Inside the least tube containing the interval, an uncovered gap receives
some mass from that containing tube. -/
theorem tubingPoint_slack_other (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) {S : Finset (Fin m)}
    (hS : S.Nonempty) (hp : S ≠ Finset.univ) (hi : Interval S) (hNot : S ∉ F) :
    0 < slack c (tubingPoint c F) S := by
  classical
  let G := insert (Finset.univ : Finset (Fin m)) F
  let upper := G.filter (fun I => S ⊆ I)
  have hUpper : upper.Nonempty := ⟨_,Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self .., Finset.subset_univ _⟩⟩
  obtain ⟨J,hJ,hMin⟩ := upper.exists_min_image Finset.card hUpper
  obtain ⟨hJG,hSJ⟩ := Finset.mem_filter.mp hJ
  have hSJstrict : S ⊂ J := Finset.ssubset_iff_subset_ne.mpr
    ⟨hSJ,fun he => (Finset.mem_insert.mp hJG).elim (fun h => hp (he.trans h))
      (fun h => hNot (he.symm ▸ h))⟩
  have hIntJ : Interval J := (Finset.mem_insert.mp hJG).elim
    (fun he => he.symm ▸ interval_univ m) (fun hJF => (hF.1 J hJF).2.2)
  let smaller := G.filter (fun I => I ⊂ J ∧ (I ∩ S).Nonempty)
  obtain ⟨a,ha,hAvoid⟩ := exists_gap_in_interval_outside_tubes hi hS smaller
    (fun I hI => by
      obtain ⟨hIG,hIJ,hInter⟩ := Finset.mem_filter.mp hI
      exact ⟨hInter,fun hSI =>
        (not_lt_of_ge (hMin I (Finset.mem_filter.mpr ⟨hIG,hSI⟩))) (Finset.card_lt_card hIJ)⟩)
    (fun A hA B hB =>
      completed_compatible hF A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  have haJ := hSJ ha
  have haAllowed : a ∈ allowedGaps F J := by
    apply mem_allowedGaps.mpr
    refine ⟨haJ,?_⟩
    intro I hIF haI
    have hIG : I ∈ G := Finset.mem_insert_of_mem hIF
    rcases completed_compatible hF J hJG I hIG with hJI | hIJ | hSep
    · exact hJI
    · by_cases he : I = J
      · exact he.symm ▸ Finset.Subset.refl J
      · have hIstrict : I ⊂ J := Finset.ssubset_iff_subset_ne.mpr ⟨hIJ,he⟩
        exact (hAvoid I (Finset.mem_filter.mpr ⟨hIG,hIstrict,
          ⟨a,Finset.mem_inter.mpr ⟨haI,ha⟩⟩⟩) haI).elim
    · exact (Finset.disjoint_left.mp hSep.1 haJ haI).elim
  have hCard : 2 ≤ J.card := by
    have hLt := Finset.card_lt_card hSJstrict
    have hPos := Finset.card_pos.mpr hS
    omega
  exact slack_allocated_pos c (allowedGaps F) (allowedGaps_valid hF) hc
    ((mem_intervalTerms _ _).mpr ⟨Finset.subset_univ _,hCard,hIntJ⟩) hSJstrict.2
    ⟨a,Finset.mem_inter.mpr ⟨ha,haAllowed⟩⟩

theorem tubingPoint_mem_region (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) :
    tubingPoint c F ∈ kinematicRegion c := by
  constructor
  · exact (mem_slice _ _).mpr
      (allocatedCoordinates_sum c _ fun I hI => (allowedGaps_valid hF I hI).2)
  · intro I hn hp hi
    by_cases hI : I ∈ F
    · rw [tubingPoint_slack_tube c hF hI]
    · exact (tubingPoint_slack_other c hc hF hn hp hi hI).le

/-- The allocation point has exactly the prescribed tight proper intervals. -/
theorem tubingPoint_slack_zero_iff (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) {J : Finset (Fin m)}
    (hn : J.Nonempty) (hp : J ≠ Finset.univ) (hi : Interval J) :
    slack c (tubingPoint c F) J = 0 ↔ J ∈ F := by
  refine ⟨?_,tubingPoint_slack_tube c hF⟩
  intro h
  by_contra hNot
  exact (tubingPoint_slack_other c hc hF hn hp hi hNot).ne' h

/-- All nonempty proper intervals with vanishing slack at the given point. -/
noncomputable def tightIntervals (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ) :
    Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.powerset.filter fun I =>
    I.Nonempty ∧ I ≠ Finset.univ ∧ Interval I ∧ slack c y I = 0

theorem mem_tightIntervals (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ) (I : Finset (Fin m)) :
    I ∈ tightIntervals c y ↔ I.Nonempty ∧ I ≠ Finset.univ ∧ Interval I ∧ slack c y I = 0 := by
  classical
  simp [tightIntervals]

theorem tightIntervals_isTubing (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {y : Fin m → ℝ} (hy : y ∈ kinematicRegion c) : IsTubing (tightIntervals c y) := by
  constructor
  · intro I hI
    obtain ⟨hn,hp,hi,_⟩ := (mem_tightIntervals c y I).mp hI
    exact ⟨hn,hp,hi⟩
  · intro A hA B hB
    obtain ⟨_,_,hIA,hZA⟩ := (mem_tightIntervals c y A).mp hA
    obtain ⟨_,_,hIB,hZB⟩ := (mem_tightIntervals c y B).mp hB
    exact compatible_of_tight c hc hy hIA hIB hZA hZB

/-- The face cut out by setting all the slacks of a tubing to zero. -/
def tubingFace (c : Finset (Fin m) → ℝ) (F : Finset (Finset (Fin m))) : Set (Fin m → ℝ) :=
  {y ∈ kinematicRegion c | ∀ I ∈ F, slack c y I = 0}

theorem tubingFace_tightIntervals (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ) :
    tubingFace c (tightIntervals c y) = activeFace c y := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1, ?_⟩
    intro I hn hp hi hZ
    exact hz.2 I ((mem_tightIntervals c y I).mpr ⟨hn,hp,hi,hZ⟩)
  · intro hz
    refine ⟨hz.1, ?_⟩
    intro I hI
    obtain ⟨hn,hp,hi,hZ⟩ := (mem_tightIntervals c y I).mp hI
    exact hz.2 I hn hp hi hZ

theorem tubingPoint_tightIntervals (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) :
    tightIntervals c (tubingPoint c F) = F := by
  ext I
  rw [mem_tightIntervals]
  constructor
  · rintro ⟨hn,hp,hi,hZ⟩
    exact (tubingPoint_slack_zero_iff c hc hF hn hp hi).mp hZ
  · intro hI
    obtain ⟨hn,hp,hi⟩ := hF.1 I hI
    exact ⟨hn,hp,hi,tubingPoint_slack_tube c hF hI⟩

theorem tubingFace_eq_activeFace (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) :
    tubingFace c F = activeFace c (tubingPoint c F) := by
  conv_lhs => rw [← tubingPoint_tightIntervals c hc hF]
  exact tubingFace_tightIntervals c _

theorem tubingPoint_mem_face (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) :
    tubingPoint c F ∈ tubingFace c F :=
  ⟨tubingPoint_mem_region c hc hF, fun _ hI => tubingPoint_slack_tube c hF hI⟩

/-- Face incidence is exactly reverse inclusion of the compatible families. -/
theorem tubingFace_subset_iff (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F G : Finset (Finset (Fin m))} (hF : IsTubing F) (hG : IsTubing G) :
    tubingFace c F ⊆ tubingFace c G ↔ G ⊆ F := by
  constructor
  · intro h I hI
    obtain ⟨hn,hp,hi⟩ := hG.1 I hI
    exact (tubingPoint_slack_zero_iff c hc hF hn hp hi).mp
      ((h (tubingPoint_mem_face c hc hF)).2 I hI)
  · intro h y hy
    exact ⟨hy.1, fun I hI => hy.2 I (h hI)⟩

/-- Realize a tubing as a nonempty convex face of the actual region. -/
noncomputable def tubingToFace (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (F : Tubing m) : KinematicFace c :=
  ⟨tubingFace c F.val, ⟨tubingPoint c F.val,tubingPoint_mem_face c hc F.property⟩,
    (tubingFace_eq_activeFace c hc F.property).symm ▸ activeFace_convex c (tubingPoint c F.val),
    (tubingFace_eq_activeFace c hc F.property).symm ▸ activeFace_isExtreme c (tubingPoint c F.val)⟩

private theorem tubingToFace_bijective (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    Function.Bijective (tubingToFace c hc) := by
  constructor
  · intro F G he
    have hEq : tubingFace c F.val = tubingFace c G.val := congrArg Subtype.val he
    exact Subtype.ext (Finset.Subset.antisymm
      ((tubingFace_subset_iff c hc G.property F.property).mp hEq.symm.le)
      ((tubingFace_subset_iff c hc F.property G.property).mp hEq.le))
  · intro F
    obtain ⟨y,hy,he⟩ := exists_activeFace_of_isExtreme c hm hc F.property.2.2
      F.property.2.1 F.property.1
    refine ⟨⟨tightIntervals c y,tightIntervals_isTubing c hc (F.property.2.2.subset hy)⟩, ?_⟩
    exact Subtype.ext ((tubingFace_tightIntervals c y).trans he.symm)

/-- The face order of the positive interval region is the path tubing order
with inclusion reversed. -/
noncomputable def tubingFaceOrderIso (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    (Tubing m)ᵒᵈ ≃o KinematicFace c where
  toEquiv := Equiv.ofBijective (tubingToFace c hc) (tubingToFace_bijective c hm hc)
  map_rel_iff' := by
    intro F G
    exact tubingFace_subset_iff c hc F.property G.property

@[simp] theorem tubingFaceOrderIso_apply (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (F : (Tubing m)ᵒᵈ) :
    (tubingFaceOrderIso c hm hc F).val = tubingFace c F.val := rfl

end MarkovScattering.WordPlanarTrees
