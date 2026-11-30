import MarkovScattering.WordCatalanCount
import MarkovScattering.WordFaceIncidence
import MarkovScattering.WordFacetWitness

open scoped BigOperators

namespace MarkovScattering.WordPlanarTrees

open WordGeometry

variable {m : ℕ}

/-- Two gap intervals can be subtree sets of one tree when one contains the other
or when a gap separates the two. -/
def Compatible (A B : Finset (Fin m)) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Separated (lineGraph m) A B

private theorem separated_mono {A B U V : Finset (Fin m)}
    (h : Separated (lineGraph m) A B) (hU : U ⊆ A) (hV : V ⊆ B) :
    Separated (lineGraph m) U V :=
  ⟨h.1.mono hU hV, fun u hu v hv => h.2 u (hU hu) v (hV hv)⟩

private theorem separated_symm {A B : Finset (Fin m)} (h : Separated (lineGraph m) A B) :
    Separated (lineGraph m) B A :=
  ⟨h.1.symm, fun b hb a ha hAdj => h.2 a ha b hb hAdj.symm⟩

theorem Compatible.symm {A B : Finset (Fin m)} (h : Compatible A B) : Compatible B A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (separated_symm h))

private theorem interval_union_of_not_separated {A B : Finset (Fin m)}
    (hA : Interval A) (hB : Interval B) (h : ¬ Separated (lineGraph m) A B) :
    Interval (A ∪ B) := by
  let S := A ∪ B
  by_contra hInterval
  obtain ⟨x, hSplit, hL, hR, _, _⟩ := split_of_not_interval hInterval
  have hSep := split_separated S x
  have hA' : A ⊆ left S x ∪ right S x := hSplit ▸ Finset.subset_union_left
  have hB' : B ⊆ left S x ∪ right S x := hSplit ▸ Finset.subset_union_right
  have notBoth (L R : Finset (Fin m)) (hU : S = L ∪ R)
      (hDis : Disjoint L R) (hR' : R.Nonempty) (ha : A ⊆ L) (hb : B ⊆ L) : False := by
    obtain ⟨r, hr⟩ := hR'
    have hr' : r ∈ S := hU.symm ▸ Finset.mem_union_right _ hr
    exact Finset.disjoint_left.mp hDis (Finset.union_subset ha hb hr') hr
  rcases interval_subset_split hA hA' hSep with hlA | hrA <;>
    rcases interval_subset_split hB hB' hSep with hlB | hrB
  · exact notBoth _ _ hSplit hSep.1 hR hlA hlB
  · exact h (separated_mono hSep hlA hrB)
  · exact h (separated_mono (separated_symm hSep) hrA hlB)
  · exact notBoth _ _ (hSplit.trans (Finset.union_comm _ _)) hSep.1.symm hL hrA hrB

private theorem intervalTerms_mono {A B : Finset (Fin m)} (h : A ⊆ B) :
    intervalTerms A ⊆ intervalTerms B := by
  intro I hI
  obtain ⟨hSub, hCard, hInterval⟩ := (mem_intervalTerms I A).mp hI
  exact (mem_intervalTerms I B).mpr ⟨hSub.trans h, hCard, hInterval⟩

private theorem intervalTerms_inter (A B : Finset (Fin m)) :
    intervalTerms (A ∩ B) = intervalTerms A ∩ intervalTerms B := by
  ext I
  simp only [mem_intervalTerms, Finset.mem_inter, Finset.subset_inter_iff]
  tauto

/-- The closed slice has nonnegative slacks on every subset, including the full
and empty sets where the slack is zero. -/
theorem region_slack_nonneg_all (c : Finset (Fin m) → ℝ) {y : Fin m → ℝ}
    (hy : y ∈ kinematicRegion c) (A : Finset (Fin m)) : 0 ≤ slack c y A := by
  by_cases hn : A.Nonempty
  · by_cases hp : A = Finset.univ
    · rw [hp, slack_full c y ((mem_slice _ _).mp hy.1)]
    · exact (interval_nonneg_iff _ (slack_additive c y)).mp hy.2 A hn hp
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [(slack_additive c y).empty]

/-- Strictly positive interval weights rule out simultaneous zeros of incompatible
intervals. The union interval appears in the valuation with strictly positive weight. -/
theorem compatible_of_tight (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {y : Fin m → ℝ} (hy : y ∈ kinematicRegion c) {A B : Finset (Fin m)}
    (hA : Interval A) (hB : Interval B) (hzA : slack c y A = 0) (hzB : slack c y B = 0) :
    Compatible A B := by
  classical
  by_contra! h
  change ¬ (A ⊆ B ∨ B ⊆ A ∨ Separated (lineGraph m) A B) at h
  have hAB : ¬ A ⊆ B := fun he => h (Or.inl he)
  have hBA : ¬ B ⊆ A := fun he => h (Or.inr (Or.inl he))
  have hSep : ¬ Separated (lineGraph m) A B := fun he => h (Or.inr (Or.inr he))
  let U := A ∪ B
  have hLarge : 2 ≤ U.card := by
    obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr hAB
    obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr hBA
    obtain ⟨haA, haB⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbB, _⟩ := Finset.mem_sdiff.mp hb
    have hab : a ≠ b := fun he => haB (he.symm ▸ hbB)
    have hs : ({a,b} : Finset (Fin m)) ⊆ U := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact hi.elim (fun he => he.symm ▸ Finset.mem_union_left _ haA)
        (fun he => he.symm ▸ Finset.mem_union_right _ hbB)
    have hCard := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simpa using hab), Finset.card_singleton] at hCard
    exact hCard
  have hU : U ∈ intervalTerms U := (mem_intervalTerms _ _).mpr
    ⟨Finset.Subset.refl _, hLarge, interval_union_of_not_separated hA hB hSep⟩
  have hNot : U ∉ intervalTerms A ∪ intervalTerms B := by
    intro hMem
    rcases Finset.mem_union.mp hMem with hMem | hMem
    · exact hBA (Finset.subset_union_right.trans ((mem_intervalTerms _ _).mp hMem).1)
    · exact hAB (Finset.subset_union_left.trans ((mem_intervalTerms _ _).mp hMem).1)
  have hStrict : (∑ I ∈ intervalTerms A ∪ intervalTerms B, c I) <
      ∑ I ∈ intervalTerms U, c I :=
    Finset.sum_lt_sum_of_subset
      (Finset.union_subset (intervalTerms_mono Finset.subset_union_left)
        (intervalTerms_mono Finset.subset_union_right)) hU hNot
      (hc U (intervalTerms_mono (Finset.subset_univ _) hU))
      (fun I hI _ => (hc I (intervalTerms_mono (Finset.subset_univ _) hI)).le)
  have hY := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := y)
  have hC := Finset.sum_union_inter (s₁ := intervalTerms A) (s₂ := intervalTerms B) (f := c)
  rw [← intervalTerms_inter] at hC
  have hnnU := region_slack_nonneg_all c hy U
  have hnnI := region_slack_nonneg_all c hy (A ∩ B)
  unfold slack at hzA hzB hnnU hnnI
  dsimp only [U] at hStrict hnnU
  linarith only [hStrict, hY, hC, hnnU, hnnI, hzA, hzB]

/-- The nonempty subtree gap sets, including the full gap set of the tree. -/
def Tree.subtreeGaps : Tree m → Finset (Finset (Fin m))
  | .tip => ∅
  | .node a L R => insert (Tree.node a L R).gaps (L.subtreeGaps ∪ R.subtreeGaps)

theorem OrderedOn.gaps_mem_subtreeGaps {T : Tree m} {S : Finset (Fin m)}
    (hT : OrderedOn T S) (hS : S.Nonempty) : S ∈ T.subtreeGaps := by
  cases T with
  | tip => exact (hS.ne_empty hT).elim
  | node a L R =>
    rw [← hT.gaps]
    exact Finset.mem_insert_self _ _

/-- Each subtree of an ordered tree on an interval is itself on an interval. -/
theorem OrderedOn.mem_subtreeGaps {T : Tree m} {S I : Finset (Fin m)}
    (hT : OrderedOn T S) (hS : Interval S) (hI : I ∈ T.subtreeGaps) :
    I.Nonempty ∧ I ⊆ S ∧ Interval I := by
  induction T generalizing S with
  | tip => exact (Finset.notMem_empty I hI).elim
  | node a L R ihL ihR =>
    have hEq := hT.gaps
    obtain ⟨ha, hL, hR⟩ := hT
    change I ∈ insert (Tree.node a L R).gaps (L.subtreeGaps ∪ R.subtreeGaps) at hI
    rcases Finset.mem_insert.mp hI with rfl | hi
    · rw [hEq]
      exact ⟨⟨a, ha⟩, Finset.Subset.refl _, hS⟩
    · rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨hn, hs, hConv⟩ := ihL hL (hS.left a) hi
        exact ⟨hn, hs.trans (left_ssubset ha).1, hConv⟩
      · obtain ⟨hn, hs, hConv⟩ := ihR hR (hS.right a) hi
        exact ⟨hn, hs.trans (right_ssubset ha).1, hConv⟩

theorem interval_subset_child {S I : Finset (Fin m)} {a : Fin m}
    (hI : Interval I) (hSub : I ⊆ S) (hNo : a ∉ I) :
    I ⊆ left S a ∨ I ⊆ right S a := by
  apply interval_subset_split hI _ (split_separated S a)
  rw [← erase_eq_split]
  intro x hx
  exact Finset.mem_erase.mpr ⟨fun h => hNo (h ▸ hx), hSub hx⟩

/-- A compatible family of strictly smaller tubes leaves an uncovered gap. -/
theorem exists_gap_outside_proper_tubes {S : Finset (Fin m)}
    (hS : Interval S) (hn : S.Nonempty) (F : Finset (Finset (Fin m)))
    (hF : ∀ I ∈ F, I.Nonempty ∧ I ⊂ S)
    (hC : ∀ A ∈ F, ∀ B ∈ F, Compatible A B) :
    ∃ a ∈ S, ∀ I ∈ F, a ∉ I := by
  by_cases hNonempty : F.Nonempty
  · obtain ⟨J, hJ, hMax⟩ := F.exists_max_image Finset.card hNonempty
    obtain ⟨a, ha, b, hb, hAdj⟩ := exists_adjacent_crossing hS (hF J hJ).1 (hF J hJ).2
    obtain ⟨hbS, hbJ⟩ := Finset.mem_sdiff.mp hb
    refine ⟨b, hbS, ?_⟩
    intro I hI hbI
    rcases hC J hJ I hI with hSub | hSub | hSep
    · have he : J ⊂ I := Finset.ssubset_iff_subset_ne.mpr
        ⟨hSub, fun h => hbJ (h.symm ▸ hbI)⟩
      exact (not_lt_of_ge (hMax I hI)) (Finset.card_lt_card he)
    · exact hbJ (hSub hbI)
    · exact hSep.2 a ha b hbI hAdj
  · obtain ⟨a, ha⟩ := hn
    exact ⟨a, ha, fun I hI => (hNonempty ⟨I,hI⟩).elim⟩

/-- Every compatible family of intervals in an interval is contained in the subtree
sets of an ordered binary tree. A largest proper tube supplies an uncovered root
gap adjacent to it. -/
theorem exists_tree_extending_tubes (S : Finset (Fin m)) (hS : Interval S)
    (F : Finset (Finset (Fin m))) (hF : ∀ I ∈ F, I.Nonempty ∧ I ⊆ S ∧ Interval I)
    (hC : ∀ A ∈ F, ∀ B ∈ F, Compatible A B) :
    ∃ T : Tree m, OrderedOn T S ∧ F ⊆ T.subtreeGaps := by
  by_cases hn : S.Nonempty
  · have hProper (I : Finset (Fin m)) (hI : I ∈ F.erase S) : I.Nonempty ∧ I ⊂ S :=
      ⟨(hF I (Finset.mem_of_mem_erase hI)).1,
        Finset.ssubset_iff_subset_ne.mpr ⟨(hF I (Finset.mem_of_mem_erase hI)).2.1,
          (Finset.mem_erase.mp hI).1⟩⟩
    obtain ⟨a, ha, hRoot⟩ := exists_gap_outside_proper_tubes hS hn (F.erase S) hProper
      (fun A hA B hB => hC A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB))
    let FL := F.filter fun I => I ⊆ left S a
    let FR := F.filter fun I => I ⊆ right S a
    obtain ⟨L, hL, hFL⟩ := exists_tree_extending_tubes (left S a) (hS.left a) FL
      (fun I hI => ⟨(hF I (Finset.mem_filter.mp hI).1).1, (Finset.mem_filter.mp hI).2,
        (hF I (Finset.mem_filter.mp hI).1).2.2⟩)
      (fun A hA B hB => hC A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
    obtain ⟨R, hR, hFR⟩ := exists_tree_extending_tubes (right S a) (hS.right a) FR
      (fun I hI => ⟨(hF I (Finset.mem_filter.mp hI).1).1, (Finset.mem_filter.mp hI).2,
        (hF I (Finset.mem_filter.mp hI).1).2.2⟩)
      (fun A hA B hB => hC A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
    have hT : OrderedOn (.node a L R) S := ⟨ha,hL,hR⟩
    refine ⟨.node a L R, hT, ?_⟩
    intro I hI
    by_cases he : I = S
    · exact he.symm ▸ hT.gaps_mem_subtreeGaps hn
    · have hNo := hRoot I (Finset.mem_erase.mpr ⟨he,hI⟩)
      rcases interval_subset_child (hF I hI).2.2 (hF I hI).2.1 hNo with hl | hr
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (hFL (Finset.mem_filter.mpr ⟨hI, hl⟩)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (hFR (Finset.mem_filter.mpr ⟨hI, hr⟩)))
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hn
    refine ⟨.tip, rfl, ?_⟩
    intro I hI
    have hEmpty : I = ∅ := Finset.subset_empty.mp (hF I hI).2.1
    exact ((hF I hI).1.ne_empty hEmpty).elim
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card (left_ssubset ha)
  · exact Finset.card_lt_card (right_ssubset ha)

end MarkovScattering.WordPlanarTrees
