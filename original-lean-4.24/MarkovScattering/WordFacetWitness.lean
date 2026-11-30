import MarkovScattering.WordGeometry
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MarkovScattering.WordGeometry

variable {m : ℕ}

/-- Every proper nonempty subset of an interval has an adjacent pair crossing its cut. -/
theorem exists_adjacent_crossing {S I : Finset (Fin m)} (hI : Interval I)
    (hS : S.Nonempty) (hproper : S ⊂ I) :
    ∃ a ∈ S, ∃ b ∈ I \ S, (lineGraph m).Adj a b := by
  classical
  by_contra! h
  have hSep : Separated (lineGraph m) S (I \ S) := by
    refine ⟨Finset.disjoint_left.mpr ?_, h⟩
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha
  have hCover : I ⊆ S ∪ (I \ S) := by
    intro a ha
    by_cases hs : a ∈ S
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hs⟩)
  rcases interval_subset_split hI hCover hSep with hs | hn
  · exact hproper.2 hs
  · obtain ⟨a, ha⟩ := hS
    exact (Finset.mem_sdiff.mp (hn (hproper.1 ha))).2 ha

private theorem interval_pair {a b : Fin m} (hAdj : (lineGraph m).Adj a b) :
    Interval ({a, b} : Finset (Fin m)) := by
  intro u hu v hv x hux hxv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
  change a.val + 1 = b.val ∨ b.val + 1 = a.val at hAdj
  change u.val ≤ x.val at hux
  change x.val ≤ v.val at hxv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  all_goals
    have hu' := congrArg Fin.val hu
    have hv' := congrArg Fin.val hv
    by_cases h : x.val = a.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))

private theorem pair_card {a b : Fin m} (hAdj : (lineGraph m).Adj a b) :
    ({a, b} : Finset (Fin m)).card = 2 := by
  have hn : a ≠ b := fun h => (lineGraph m).loopless a (h ▸ hAdj)
  rw [Finset.card_insert_of_notMem (by simpa using hn), Finset.card_singleton]

private theorem interval_insert_of_adjacent {I : Finset (Fin m)} {a b : Fin m}
    (hI : Interval I) (ha : a ∈ I) (hAdj : (lineGraph m).Adj a b) :
    Interval (insert b I) := by
  intro u hu v hv x hux hxv
  rw [Finset.mem_insert] at hu hv ⊢
  by_cases hxb : x = b
  · exact Or.inl hxb
  · right
    have hxne : x.val ≠ b.val := fun he => hxb (Fin.ext he)
    change a.val + 1 = b.val ∨ b.val + 1 = a.val at hAdj
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rw [hu] at hux
      rw [hv] at hxv
      exact (hxb (le_antisymm hxv hux)).elim
    · apply hI a ha v hv x _ hxv
      rw [hu] at hux
      change b.val ≤ x.val at hux
      change a.val ≤ x.val
      omega
    · apply hI u hu a ha x hux
      rw [hv] at hxv
      change x.val ≤ b.val at hxv
      change x.val ≤ a.val
      omega
    · exact hI u hu v hv x hux hxv

section Allocation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Allocate each fixed interval weight uniformly to a chosen subset of its gaps. -/
noncomputable def allocatedCoordinates (c : Finset (Fin m) → K)
    (support : Finset (Fin m) → Finset (Fin m)) (a : Fin m) : K :=
  ∑ I ∈ intervalTerms Finset.univ, if a ∈ support I then c I / ((support I).card : K) else 0

private def allocatedCharge (c : Finset (Fin m) → K)
    (support : Finset (Fin m) → Finset (Fin m)) (S I : Finset (Fin m)) : K :=
  ((S ∩ support I).card : K) * (c I / ((support I).card : K))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_allocated (c : Finset (Fin m) → K)
    (support : Finset (Fin m) → Finset (Fin m)) (S : Finset (Fin m)) :
    (∑ a ∈ S, allocatedCoordinates c support a) =
      ∑ I ∈ intervalTerms Finset.univ, allocatedCharge c support S I := by
  unfold allocatedCoordinates
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.sum_filter]
  have h : S.filter (fun a => a ∈ support I) = S ∩ support I := by
    ext a
    simp
  rw [h, Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem allocatedCharge_eq (c : Finset (Fin m) → K)
    (support : Finset (Fin m) → Finset (Fin m)) {S I : Finset (Fin m)}
    (hS : support I ⊆ S) (hI : (support I).Nonempty) : allocatedCharge c support S I = c I := by
  unfold allocatedCharge
  have hEq : S ∩ support I = support I :=
    Finset.inter_eq_right.mpr hS
  rw [hEq, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀, mul_one]
  exact (Nat.cast_pos.mpr (Finset.card_pos.mpr hI) : (0 : K) < ((support I).card : K)).ne'

theorem allocatedCoordinates_sum (c : Finset (Fin m) → K)
    (support : Finset (Fin m) → Finset (Fin m))
    (hSupport : ∀ I ∈ intervalTerms Finset.univ, (support I).Nonempty) :
    ∑ a, allocatedCoordinates c support a = scale c := by
  rw [sum_allocated, scale]
  exact Finset.sum_congr rfl fun I hI =>
    allocatedCharge_eq c support (Finset.subset_univ _) (hSupport I hI)

private theorem slack_allocated (c : Finset (Fin m) → K)
    (support : Finset (Fin m) → Finset (Fin m))
    (hSupport : ∀ I ∈ intervalTerms Finset.univ, support I ⊆ I ∧ (support I).Nonempty)
    (S : Finset (Fin m)) :
    slack c (allocatedCoordinates c support) S =
      ∑ I ∈ intervalTerms Finset.univ, if I ⊆ S then 0 else allocatedCharge c support S I := by
  have hEq : intervalTerms S = (intervalTerms Finset.univ).filter (fun I => I ⊆ S) := by
    ext I
    simp only [mem_intervalTerms, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  rw [slack, sum_allocated, hEq, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hi : I ⊆ S
  · rw [if_pos hi, if_pos hi, allocatedCharge_eq c support ((hSupport I hI).1.trans hi)
      (hSupport I hI).2, sub_self]
  · rw [if_neg hi, if_neg hi, sub_zero]

/-- A positive weight allocated into a set from a crossing interval makes its
slack strictly positive. -/
theorem slack_allocated_pos (c : Finset (Fin m) → K)
    (support : Finset (Fin m) → Finset (Fin m))
    (hSupport : ∀ I ∈ intervalTerms Finset.univ, support I ⊆ I ∧ (support I).Nonempty)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {S I : Finset (Fin m)} (hI : I ∈ intervalTerms Finset.univ)
    (hOut : ¬ I ⊆ S) (hIn : (S ∩ support I).Nonempty) :
    0 < slack c (allocatedCoordinates c support) S := by
  rw [slack_allocated c support hSupport]
  apply Finset.sum_pos'
  · intro J hJ
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (hc J hJ).le (Nat.cast_nonneg _))
  · refine ⟨I, hI, ?_⟩
    rw [if_neg hOut]
    exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hIn))
      (div_pos (hc I hI) (Nat.cast_pos.mpr (Finset.card_pos.mpr (hSupport I hI).2)))

/-- A set has zero slack when every interval crossing it allocates its weight
outside it. -/
theorem slack_allocated_zero (c : Finset (Fin m) → K)
    (support : Finset (Fin m) → Finset (Fin m))
    (hSupport : ∀ I ∈ intervalTerms Finset.univ, support I ⊆ I ∧ (support I).Nonempty)
    (S : Finset (Fin m))
    (hDisjoint : ∀ I ∈ intervalTerms Finset.univ, ¬ I ⊆ S → Disjoint S (support I)) :
    slack c (allocatedCoordinates c support) S = 0 := by
  rw [slack_allocated c support hSupport]
  apply Finset.sum_eq_zero
  intro I hI
  split_ifs with hs
  · rfl
  · simp [allocatedCharge, (Finset.disjoint_iff_inter_eq_empty.mp (hDisjoint I hI hs))]

private theorem intervalTerms_nonempty {I : Finset (Fin m)}
    (hI : I ∈ intervalTerms Finset.univ) : I.Nonempty := by
  have hcard := ((mem_intervalTerms I _).mp hI).2.1
  exact Finset.card_pos.mp (by omega)

/-- Uniform allocation to every gap of each interval gives a point with all proper
intervals strictly positive. -/
theorem exists_interior (c : Finset (Fin m) → K)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ∃ y : Fin m → K, (∑ a, y a = scale c) ∧ InInterior c y := by
  let support : Finset (Fin m) → Finset (Fin m) := id
  have hSupport (I : Finset (Fin m)) (hI : I ∈ intervalTerms Finset.univ) :
      support I ⊆ I ∧ (support I).Nonempty :=
    ⟨Finset.Subset.refl _, intervalTerms_nonempty hI⟩
  refine ⟨allocatedCoordinates c support,
    allocatedCoordinates_sum c support (fun I hI => (hSupport I hI).2), ?_⟩
  intro S hS hProper _
  have hStrict : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, hProper⟩
  obtain ⟨a, ha, b, hb, hab⟩ := exists_adjacent_crossing (interval_univ m) hS hStrict
  have hbNot := (Finset.mem_sdiff.mp hb).2
  apply slack_allocated_pos c support hSupport hc (I := {a,b})
  · exact (mem_intervalTerms _ _).mpr ⟨Finset.subset_univ _, (pair_card hab).ge, interval_pair hab⟩
  · intro hSub
    exact hbNot (hSub (by simp))
  · exact ⟨a, Finset.mem_inter.mpr ⟨ha, by simp [support]⟩⟩

private def facetSupport (S I : Finset (Fin m)) : Finset (Fin m) :=
  if I ⊆ S then I else I \ S

private theorem facetSupport_valid (S I : Finset (Fin m)) (hI : I ∈ intervalTerms Finset.univ) :
    facetSupport S I ⊆ I ∧ (facetSupport S I).Nonempty := by
  unfold facetSupport
  split_ifs with hs
  · exact ⟨Finset.Subset.refl _, intervalTerms_nonempty hI⟩
  · exact ⟨Finset.sdiff_subset, Finset.sdiff_nonempty.mpr hs⟩

/-- For any designated proper nonempty interval, there is a point of the slice
where exactly that interval has zero slack. -/
theorem exists_single_facet (c : Finset (Fin m) → K)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (S : Finset (Fin m)) (hInt : Interval S) :
    ∃ y : Fin m → K, (∑ a, y a = scale c) ∧ InRegion c y ∧ slack c y S = 0 ∧
      ∀ J, J.Nonempty → J ≠ Finset.univ → Interval J → J ≠ S → 0 < slack c y J := by
  let support := facetSupport S
  have hSupport := facetSupport_valid S
  let y := allocatedCoordinates c support
  have hSum : ∑ a, y a = scale c :=
    allocatedCoordinates_sum c support (fun I hI => (hSupport I hI).2)
  have hZero : slack c y S = 0 := by
    apply slack_allocated_zero c support hSupport S
    intro I _ hOut
    simp only [support, facetSupport, if_neg hOut]
    exact Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have hRest (J : Finset (Fin m)) (hJ : J.Nonempty) (hJProper : J ≠ Finset.univ)
      (hJInt : Interval J) (hJS : J ≠ S) : 0 < slack c y J := by
    by_cases hInside : J ⊆ S
    · have hStrict : J ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hInside, hJS⟩
      obtain ⟨a, ha, b, hb, hab⟩ := exists_adjacent_crossing hInt hJ hStrict
      obtain ⟨hbS, hbJ⟩ := Finset.mem_sdiff.mp hb
      have hSub : ({a,b} : Finset (Fin m)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hInside ha
        · exact hbS
      apply slack_allocated_pos c support hSupport hc (I := {a,b})
      · exact (mem_intervalTerms _ _).mpr
          ⟨Finset.subset_univ _, (pair_card hab).ge, interval_pair hab⟩
      · intro h
        exact hbJ (h (by simp))
      · exact ⟨a, Finset.mem_inter.mpr ⟨ha, by simp [support, facetSupport, hSub]⟩⟩
    · obtain ⟨k, hk⟩ := Finset.sdiff_nonempty.mpr hInside
      obtain ⟨hkJ, hkS⟩ := Finset.mem_sdiff.mp hk
      have hStrict : J ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, hJProper⟩
      obtain ⟨a, ha, b, hb, hab⟩ := exists_adjacent_crossing (interval_univ m) hJ hStrict
      have hbJ := (Finset.mem_sdiff.mp hb).2
      have hCard : 2 ≤ (insert b J).card := by
        rw [Finset.card_insert_of_notMem hbJ]
        have h := Finset.card_pos.mpr hJ
        omega
      have hSub : ¬ insert b J ⊆ S := fun h => hkS (h (Finset.mem_insert_of_mem hkJ))
      apply slack_allocated_pos c support hSupport hc (I := insert b J)
      · exact (mem_intervalTerms _ _).mpr
          ⟨Finset.subset_univ _, hCard, interval_insert_of_adjacent hJInt ha hab⟩
      · intro h
        exact hbJ (h (Finset.mem_insert_self ..))
      · refine ⟨k, Finset.mem_inter.mpr ⟨hkJ, ?_⟩⟩
        simp only [support, facetSupport, if_neg hSub]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hkJ, hkS⟩
  refine ⟨y, hSum, ?_, hZero, hRest⟩
  intro J hJ hJProper hJInt
  by_cases he : J = S
  · simp [he, hZero]
  · exact (hRest J hJ hJProper hJInt he).le

private def shift (a b : Fin m) (t : K) (y : Fin m → K) (x : Fin m) : K :=
  y x + (if b = x then t else 0) - (if a = x then t else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_shift (a b : Fin m) (t : K) (y : Fin m → K) (J : Finset (Fin m)) :
    (∑ x ∈ J, shift a b t y x) =
      (∑ x ∈ J, y x) + (if b ∈ J then t else 0) - (if a ∈ J then t else 0) := by
  simp [shift, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem slack_shift (c : Finset (Fin m) → K) (y : Fin m → K)
    (a b : Fin m) (t : K) (J : Finset (Fin m)) :
    slack c (shift a b t y) J =
      slack c y J + (if b ∈ J then t else 0) - (if a ∈ J then t else 0) := by
  unfold slack
  rw [sum_shift]
  ring

/-- Every proper interval inequality is necessary: a point on the same affine
slice can violate that inequality while satisfying all the others strictly. -/
theorem interval_constraint_irredundant (c : Finset (Fin m) → K)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (S : Finset (Fin m)) (hS : S.Nonempty) (hProper : S ≠ Finset.univ) (hInt : Interval S) :
    ∃ y : Fin m → K, (∑ a, y a = scale c) ∧ slack c y S < 0 ∧
      ∀ J, J.Nonempty → J ≠ Finset.univ → Interval J → J ≠ S → 0 < slack c y J := by
  classical
  obtain ⟨y, hSum, _, hZero, hRest⟩ := exists_single_facet c hc S hInt
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr
    (show ¬ Finset.univ ⊆ S from fun h => hProper (Finset.eq_univ_of_forall fun x =>
      h (Finset.mem_univ x)))
  have hbS := (Finset.mem_sdiff.mp hb).2
  let other : Finset (Finset (Fin m)) := Finset.univ.powerset.filter fun J =>
    J.Nonempty ∧ J ≠ Finset.univ ∧ Interval J ∧ J ≠ S
  let vals : Finset K := insert 1 (other.image (slack c y))
  have hVals : vals.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let d := vals.min' hVals
  have hd : 0 < d := by
    change 0 < vals.min' hVals
    have hMem := vals.min'_mem hVals
    rcases Finset.mem_insert.mp hMem with he | hi
    · exact he.symm ▸ zero_lt_one
    · obtain ⟨J, hJ, he⟩ := Finset.mem_image.mp hi
      obtain ⟨hn, hp, hInterval, hjS⟩ := (Finset.mem_filter.mp hJ).2
      exact he ▸ hRest J hn hp hInterval hjS
  let t := d / 2
  have ht : 0 < t := half_pos hd
  refine ⟨shift a b t y, ?_, ?_, ?_⟩
  · rw [sum_shift]
    simp [hSum]
  · rw [slack_shift, if_neg hbS, if_pos ha, hZero, zero_add, zero_sub]
    exact neg_lt_zero.mpr ht
  · intro J hn hp hInterval hjS
    have hJ : J ∈ other := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hn, hp, hInterval, hjS⟩
    have hL : t < slack c y J := (half_lt_self hd).trans_le
      (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hJ)))
    have hSub : 0 < slack c y J - t := sub_pos.mpr hL
    rw [slack_shift]
    split_ifs <;> first
      | simpa only [add_sub_cancel_right] using hRest J hn hp hInterval hjS
      | simpa only [add_zero] using hSub
      | simpa only [sub_zero, add_zero] using hRest J hn hp hInterval hjS
      | simpa only [sub_zero] using add_pos (hRest J hn hp hInterval hjS) ht

/-- At a point with only one vanishing interval, all other proper nonempty
subset slacks are strictly positive as well. -/
theorem other_subset_pos_of_single_facet (c : Finset (Fin m) → K) (y : Fin m → K)
    (J : Finset (Fin m)) (hR : InRegion c y)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y I)
    (S : Finset (Fin m)) (hS : S.Nonempty) (hp : S ≠ Finset.univ) (hNe : S ≠ J) :
    0 < slack c y S := by
  by_cases hInt : Interval S
  · exact hRest S hS hp hInt hNe
  · obtain ⟨x, hSplit, hL, hR', hl, hr⟩ := split_of_not_interval hInt
    have hlp : left S x ≠ Finset.univ :=
      (Finset.ssubset_of_ssubset_of_subset hl (Finset.subset_univ _)).ne
    have hrp : right S x ≠ Finset.univ :=
      (Finset.ssubset_of_ssubset_of_subset hr (Finset.subset_univ _)).ne
    have hNonneg := (interval_nonneg_iff _ (slack_additive c y)).mp hR
    have hsep := split_separated S x
    rw [hSplit, slack_additive c y (Finset.subset_univ _) hsep]
    by_cases hJ : left S x = J
    · have hn : right S x ≠ J := by
        intro he
        obtain ⟨a, ha⟩ := hL
        exact Finset.disjoint_left.mp hsep.1 ha (he.symm ▸ hJ ▸ ha)
      exact add_pos_of_nonneg_of_pos (hNonneg _ hL hlp)
        (other_subset_pos_of_single_facet c y J hR hRest _ hR' hrp hn)
    · exact add_pos_of_pos_of_nonneg
        (other_subset_pos_of_single_facet c y J hR hRest _ hL hlp hJ)
        (hNonneg _ hR' hrp)
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card hr
  · exact Finset.card_lt_card hl

end Allocation

end MarkovScattering.WordGeometry
