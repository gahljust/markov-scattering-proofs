import MarkovScattering.WordCatalanDimension
import MarkovScattering.WordRestrictedReturn
import MarkovScattering.WordFacets

open scoped BigOperators

namespace MarkovScattering.WordGeometry

open WordPlanarTrees WordResidue

variable {m : ℕ}

/-- The total coefficient mass of intervals contained in a gap set. -/
noncomputable def containedMass (c : Finset (Fin m) → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ I ∈ intervalTerms S, c I

private theorem intervalTerms_subset {A B : Finset (Fin m)} (h : A ⊆ B) :
    intervalTerms A ⊆ intervalTerms B := by
  intro I hI
  obtain ⟨hSub,hCard,hIvl⟩ := (mem_intervalTerms _ _).mp hI
  exact (mem_intervalTerms _ _).mpr ⟨hSub.trans h,hCard,hIvl⟩

private theorem intervalTerms_inter_local (A B : Finset (Fin m)) :
    intervalTerms (A ∩ B) = intervalTerms A ∩ intervalTerms B := by
  ext I
  simp only [mem_intervalTerms,Finset.mem_inter,Finset.subset_inter_iff]
  tauto

/-- Convexity of the interval mass gives the slack submodular inequality. -/
theorem slack_submodular (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 ≤ c I)
    (y : Fin m → ℝ) (A B : Finset (Fin m)) :
    slack c y (A ∪ B) + slack c y (A ∩ B) ≤ slack c y A + slack c y B := by
  have hSum := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := y)
  have hCoeff := Finset.sum_union_inter (s₁ := intervalTerms A) (s₂ := intervalTerms B) (f := c)
  rw [← intervalTerms_inter_local] at hCoeff
  have hInc : intervalTerms A ∪ intervalTerms B ⊆ intervalTerms (A ∪ B) :=
    Finset.union_subset (intervalTerms_subset Finset.subset_union_left)
      (intervalTerms_subset Finset.subset_union_right)
  have hMono : (∑ I ∈ intervalTerms A ∪ intervalTerms B, c I) ≤
      ∑ I ∈ intervalTerms (A ∪ B), c I :=
    Finset.sum_le_sum_of_subset_of_nonneg hInc
      (fun I hI _ => hc I (intervalTerms_subset (Finset.subset_univ _) hI))
  unfold slack
  linarith only [hSum,hCoeff,hMono]

/-- The increasing embedding selecting a finite set of original gaps. -/
noncomputable def gapEmbedding (B : Finset (Fin m)) : Fin B.card ↪o Fin m :=
  B.orderEmbOfFin rfl

theorem gapEmbedding_mem (B : Finset (Fin m)) (i : Fin B.card) :
    gapEmbedding B i ∈ B := B.orderEmbOfFin_mem rfl i

@[simp] theorem gapEmbedding_map_univ (B : Finset (Fin m)) :
    Finset.univ.map (gapEmbedding B).toEmbedding = B := B.map_orderEmbOfFin_univ rfl

theorem exists_gapEmbedding_preimage {B : Finset (Fin m)} {a : Fin m} (ha : a ∈ B) :
    ∃ i, gapEmbedding B i = a := by
  obtain ⟨i,hi⟩ := (B.orderIsoOfFin rfl).surjective ⟨a,ha⟩
  exact ⟨i,congrArg Subtype.val hi⟩

/-- A coordinate subset retained by deleting all original gaps outside B. -/
noncomputable def retained (B I : Finset (Fin m)) : Finset (Fin B.card) :=
  Finset.univ.filter (fun i => gapEmbedding B i ∈ I)

@[simp] theorem mem_retained {B I : Finset (Fin m)} {i : Fin B.card} :
    i ∈ retained B I ↔ gapEmbedding B i ∈ I := by simp [retained]

theorem retained_map (B I : Finset (Fin m)) :
    (retained B I).map (gapEmbedding B).toEmbedding = I ∩ B := by
  ext a
  rw [Finset.mem_map,Finset.mem_inter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨mem_retained.mp hi,gapEmbedding_mem B i⟩
  · rintro ⟨ha,hB⟩
    obtain ⟨i,hi⟩ := exists_gapEmbedding_preimage hB
    exact ⟨i,mem_retained.mpr (hi.symm ▸ ha),hi⟩

theorem gapEmbedding_map_subset (B : Finset (Fin m)) (A : Finset (Fin B.card)) :
    A.map (gapEmbedding B).toEmbedding ⊆ B := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
  exact gapEmbedding_mem B i

/-- Pull coordinates back along the increasing enumeration of a gap subset. -/
noncomputable def pullCoordinates (B : Finset (Fin m)) : (Fin m → ℝ) →ₗ[ℝ] (Fin B.card → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (gapEmbedding B i)

@[simp] theorem pullCoordinates_apply (B : Finset (Fin m)) (y : Fin m → ℝ) (i : Fin B.card) :
    pullCoordinates B y i = y (gapEmbedding B i) := rfl

theorem sum_pullCoordinates (B : Finset (Fin m)) (y : Fin m → ℝ) (A : Finset (Fin B.card)) :
    ∑ i ∈ A, pullCoordinates B y i = ∑ a ∈ A.map (gapEmbedding B).toEmbedding, y a := by
  rw [Finset.sum_map]
  rfl

private theorem splitCoordinates_bijective (J : Finset (Fin m)) :
    Function.Bijective ((pullCoordinates J).prod (pullCoordinates (outside J))) := by
  constructor
  · intro y z he
    funext i
    by_cases hi : i ∈ J
    · obtain ⟨a,rfl⟩ := exists_gapEmbedding_preimage hi
      exact congrFun (congrArg Prod.fst he) a
    · have hOut : i ∈ outside J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      obtain ⟨a,rfl⟩ := exists_gapEmbedding_preimage hOut
      exact congrFun (congrArg Prod.snd he) a
  · intro p
    let eIn := J.orderIsoOfFin rfl
    let eOut := (outside J).orderIsoOfFin rfl
    let y (a : Fin m) : ℝ :=
      if h : a ∈ J then p.1 (eIn.symm ⟨a,h⟩)
      else p.2 (eOut.symm ⟨a,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩)
    refine ⟨y,Prod.ext ?_ ?_⟩
    · funext i
      change y (gapEmbedding J i) = p.1 i
      have h := gapEmbedding_mem J i
      dsimp only [y]
      rw [dif_pos h]
      have he : (⟨gapEmbedding J i,h⟩ : J) = eIn i := Subtype.ext rfl
      rw [he, eIn.symm_apply_apply]
    · funext i
      change y (gapEmbedding (outside J) i) = p.2 i
      have h := (Finset.mem_sdiff.mp (gapEmbedding_mem (outside J) i)).2
      dsimp only [y]
      rw [dif_neg h]
      have he : (⟨gapEmbedding (outside J) i, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,h⟩⟩ : outside J) = eOut i := Subtype.ext rfl
      rw [he, eOut.symm_apply_apply]

/-- Split the original coordinates into the channel and the surviving gaps. -/
noncomputable def splitCoordinates (J : Finset (Fin m)) :
    (Fin m → ℝ) ≃ₗ[ℝ] ((Fin J.card → ℝ) × (Fin (outside J).card → ℝ)) :=
  LinearEquiv.ofBijective _ (splitCoordinates_bijective J)

@[simp] theorem splitCoordinates_apply (J : Finset (Fin m)) (y : Fin m → ℝ) :
    splitCoordinates J y = (pullCoordinates J y,pullCoordinates (outside J) y) := rfl

/-- The lower region obtained by retaining only intervals wholly inside the channel. -/
def innerChannelRegion (c : Finset (Fin m) → ℝ) (J : Finset (Fin m)) :
    Set (Fin J.card → ℝ) :=
  {x | (∑ i, x i) = containedMass c J ∧ ∀ A : Finset (Fin J.card),
    containedMass c (A.map (gapEmbedding J).toEmbedding) ≤ ∑ i ∈ A, x i}

/-- The unshifted outer lower region. Its valuation is the increase of contained
mass when surviving gaps are joined to the cut channel. -/
def outerChannelRegion (c : Finset (Fin m) → ℝ) (J : Finset (Fin m)) :
    Set (Fin (outside J).card → ℝ) :=
  {x | (∑ i, x i) = scale c - containedMass c J ∧ ∀ A : Finset (Fin (outside J).card),
    containedMass c (J ∪ A.map (gapEmbedding (outside J)).toEmbedding) - containedMass c J ≤
      ∑ i ∈ A, x i}

private theorem disjoint_channel_map (J : Finset (Fin m)) (A : Finset (Fin (outside J).card)) :
    Disjoint J (A.map (gapEmbedding (outside J)).toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro i hi hm
  exact (Finset.mem_sdiff.mp (gapEmbedding_map_subset _ _ hm)).2 hi

private theorem sum_split_total (J : Finset (Fin m)) (y : Fin m → ℝ) :
    (∑ a, y a) = (∑ i, pullCoordinates J y i) + ∑ i, pullCoordinates (outside J) y i := by
  rw [sum_pullCoordinates, sum_pullCoordinates, gapEmbedding_map_univ, gapEmbedding_map_univ]
  have hDis : Disjoint J (outside J) := Finset.disjoint_left.mpr
    (fun i hi ho => (Finset.mem_sdiff.mp ho).2 hi)
  rw [← Finset.sum_union hDis, outside, Finset.union_sdiff_of_subset (Finset.subset_univ _)]

/-- The facet is the exact product of its restricted and contracted lower
regions in independent coordinates. The reverse inclusion uses slack
submodularity, so it enforces even intervals crossing the channel. -/
theorem mem_intervalFace_iff_split (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 ≤ c I) (J : Finset (Fin m))
    (y : Fin m → ℝ) : y ∈ intervalFace c J ↔
      splitCoordinates J y ∈ innerChannelRegion c J ×ˢ outerChannelRegion c J := by
  rw [splitCoordinates_apply]
  constructor
  · intro hy
    have hIn : (∑ i, pullCoordinates J y i) = containedMass c J := by
      rw [sum_pullCoordinates, gapEmbedding_map_univ]
      exact sub_eq_zero.mp hy.2
    refine ⟨⟨hIn,?_⟩,⟨?_,?_⟩⟩
    · intro A
      rw [sum_pullCoordinates]
      exact sub_nonneg.mp (region_slack_nonneg_all c hy.1 _)
    · have hTotal := sum_split_total J y
      rw [((mem_slice _ _).mp hy.1.1),hIn] at hTotal
      linarith only [hTotal]
    · intro A
      have hNonneg := region_slack_nonneg_all c hy.1 (J ∪ A.map (gapEmbedding (outside J)).toEmbedding)
      unfold slack at hNonneg
      have hSumJ : (∑ i ∈ J, y i) = containedMass c J := by
        simpa only [sum_pullCoordinates,gapEmbedding_map_univ] using hIn
      rw [Finset.sum_union (disjoint_channel_map J A), ← sum_pullCoordinates (outside J) y A,
        hSumJ] at hNonneg
      dsimp only [containedMass] at *
      linarith only [hNonneg]
  · rintro ⟨⟨hIn,hInner⟩,⟨hOut,hOuter⟩⟩
    have hSumJ : (∑ i ∈ J, y i) = containedMass c J := by
      rw [sum_pullCoordinates,gapEmbedding_map_univ] at hIn
      exact hIn
    have hZero : slack c y J = 0 := sub_eq_zero.mpr hSumJ
    have hTotal : y ∈ slice c := by
      apply (mem_slice _ _).mpr
      rw [sum_split_total J y,hIn,hOut]
      ring
    refine ⟨⟨hTotal,?_⟩,hZero⟩
    intro S _ _ _
    have hInside := hInner (retained J S)
    rw [sum_pullCoordinates, retained_map] at hInside
    have hInter : 0 ≤ slack c y (S ∩ J) := sub_nonneg.mpr hInside
    have hOutside := hOuter (retained (outside J) S)
    rw [sum_pullCoordinates, retained_map] at hOutside
    have hUnion : J ∪ (S ∩ outside J) = S ∪ J := by
      ext i
      simp [outside]
      tauto
    have hDis : Disjoint J (S ∩ outside J) := by
      apply Finset.disjoint_left.mpr
      exact fun i hi ho => (Finset.mem_sdiff.mp (Finset.mem_inter.mp ho).2).2 hi
    have hUL : 0 ≤ slack c y (S ∪ J) := by
      rw [← hUnion, slack, Finset.sum_union hDis, hSumJ]
      dsimp only [containedMass] at *
      linarith only [hOutside]
    have hSub := slack_submodular c hc y S J
    linarith only [hSub,hInter,hUL,hZero]

theorem splitCoordinates_image_intervalFace (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 ≤ c I) (J : Finset (Fin m)) :
    splitCoordinates J '' intervalFace c J = innerChannelRegion c J ×ˢ outerChannelRegion c J := by
  ext p
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_intervalFace_iff_split c hc J y).mp hy
  · intro hp
    refine ⟨(splitCoordinates J).symm p, (mem_intervalFace_iff_split c hc J _).mpr ?_,
      (splitCoordinates J).apply_symm_apply p⟩
    rwa [(splitCoordinates J).apply_symm_apply p]

end MarkovScattering.WordGeometry
