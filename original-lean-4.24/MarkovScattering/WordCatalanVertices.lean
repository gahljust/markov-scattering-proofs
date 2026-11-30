import MarkovScattering.WordCatalanTubes
import Mathlib.Data.Set.Card

open scoped BigOperators

namespace MarkovScattering.WordPlanarTrees

open WordGeometry

variable {m : ℕ}

/-- Select the highest node of the tree that belongs to a given interval. -/
def Tree.pivot : Tree m → Finset (Fin m) → Option (Fin m)
  | .tip, _ => none
  | .node a L R, I => if a ∈ I then some a else
      if I ⊆ L.gaps then L.pivot I else R.pivot I

theorem Tree.pivot_mem {T : Tree m} {I : Finset (Fin m)} {a : Fin m}
    (h : T.pivot I = some a) : a ∈ I := by
  induction T with
  | tip => cases h
  | node b L R ihL ihR =>
    rw [Tree.pivot] at h
    split_ifs at h with hB hl
    · exact (Option.some.inj h) ▸ hB
    · exact ihL h
    · exact ihR h

/-- In an ordered tree, the pivot is defined for every nonempty subinterval. -/
theorem OrderedOn.pivot_exists {T : Tree m} {S I : Finset (Fin m)}
    (hT : OrderedOn T S) (hI : Interval I) (hn : I.Nonempty) (hIS : I ⊆ S) :
    ∃ a ∈ I, T.pivot I = some a := by
  induction T generalizing S with
  | tip =>
    change S = ∅ at hT
    exact (hn.ne_empty (Finset.subset_empty.mp (hT ▸ hIS))).elim
  | node a L R ihL ihR =>
    obtain ⟨_, hL, hR⟩ := hT
    by_cases ha : a ∈ I
    · exact ⟨a, ha, by rw [Tree.pivot, if_pos ha]⟩
    · rcases interval_subset_child hI hIS ha with hl | hr
      · have hSub : I ⊆ L.gaps := hL.gaps.symm ▸ hl
        simpa only [Tree.pivot, if_neg ha, if_pos hSub] using ihL hL hl
      · by_cases hSub : I ⊆ L.gaps
        · simpa only [Tree.pivot, if_neg ha, if_pos hSub] using ihL hL (hL.gaps ▸ hSub)
        · simpa only [Tree.pivot, if_neg ha, if_neg hSub] using ihR hR hr

/-- An interval is charged inside a subtree exactly when that interval is
itself wholly contained in that subtree. -/
theorem OrderedOn.pivot_mem_subtree_iff {T : Tree m} {S I J : Finset (Fin m)}
    (hT : OrderedOn T S) (hS : Interval S) (hI : Interval I)
    (hIS : I ⊆ S) {a : Fin m} (hP : T.pivot I = some a)
    (hJ : J ∈ T.subtreeGaps) : a ∈ J ↔ I ⊆ J := by
  refine ⟨?_, fun h => h (Tree.pivot_mem hP)⟩
  intro ha
  induction T generalizing S with
  | tip => cases hP
  | node b L R ihL ihR =>
    have hEq := hT.gaps
    obtain ⟨hb, hL, hR⟩ := hT
    change J ∈ insert (Tree.node b L R).gaps (L.subtreeGaps ∪ R.subtreeGaps) at hJ
    rcases Finset.mem_insert.mp hJ with hRoot | hSubtree
    · simpa only [hRoot, hEq] using hIS
    · have hSep := (split_separated S b).1
      have hStep : (b ∈ I ∧ b = a) ∨
          (I ⊆ left S b ∧ L.pivot I = some a) ∨
          (I ⊆ right S b ∧ R.pivot I = some a) := by
        by_cases hB : b ∈ I
        · exact Or.inl ⟨hB, Option.some.inj (by simpa [Tree.pivot,hB] using hP)⟩
        · by_cases hl : I ⊆ L.gaps
          · exact Or.inr (Or.inl ⟨hL.gaps ▸ hl, by simpa [Tree.pivot,hB,hl] using hP⟩)
          · have hr : I ⊆ right S b := (interval_subset_child hI hIS hB).resolve_left
              (fun h' => hl (hL.gaps.symm ▸ h'))
            exact Or.inr (Or.inr ⟨hr, by simpa [Tree.pivot,hB,hl] using hP⟩)
      rcases Finset.mem_union.mp hSubtree with hj | hj
      · have hjL := (hL.mem_subtreeGaps (hS.left b) hj).2.1 ha
        rcases hStep with ⟨_,he⟩ | ⟨hIL,hPL⟩ | ⟨hIR,hPR⟩
        · have hBad : b ∈ left S b := he.symm ▸ hjL
          exact ((lt_irrefl b) (Finset.mem_filter.mp hBad).2).elim
        · exact ihL hL (hS.left b) hIL hPL hj
        · exact (Finset.disjoint_left.mp hSep hjL (hIR (Tree.pivot_mem hPR))).elim
      · have hjR := (hR.mem_subtreeGaps (hS.right b) hj).2.1 ha
        rcases hStep with ⟨_,he⟩ | ⟨hIL,hPL⟩ | ⟨hIR,hPR⟩
        · have hBad : b ∈ right S b := he.symm ▸ hjR
          exact ((lt_irrefl b) (Finset.mem_filter.mp hBad).2).elim
        · exact (Finset.disjoint_left.mp hSep (hIL (Tree.pivot_mem hPL)) hjR).elim
        · exact ihR hR (hS.right b) hIR hPR hj

/-- The point obtained by charging each fixed interval weight to its highest
node in the planar tree. -/
noncomputable def treePoint (c : Finset (Fin m) → ℝ) (T : Tree m) (a : Fin m) : ℝ :=
  ∑ I ∈ intervalTerms Finset.univ, if T.pivot I = some a then c I else 0

private noncomputable def charge (c : Finset (Fin m) → ℝ) (T : Tree m)
    (S I : Finset (Fin m)) : ℝ :=
  match T.pivot I with
  | none => 0
  | some a => if a ∈ S then c I else 0

theorem sum_treePoint (c : Finset (Fin m) → ℝ) (T : Tree m) (S : Finset (Fin m)) :
    ∑ a ∈ S, treePoint c T a = ∑ I ∈ intervalTerms Finset.univ, charge c T S I := by
  unfold treePoint
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  cases hp : T.pivot I with
  | none => simp [charge,hp]
  | some a => simp [charge,hp,Finset.sum_ite_eq]

private theorem pivot_exists_global {T : Tree m} (hT : OrderedOn T Finset.univ)
    {I : Finset (Fin m)} (hI : I ∈ intervalTerms Finset.univ) :
    ∃ a ∈ I, T.pivot I = some a := by
  obtain ⟨hSub, hCard, hInterval⟩ := (mem_intervalTerms _ _).mp hI
  exact hT.pivot_exists hInterval (Finset.card_pos.mp (by omega)) hSub

private theorem intervalTerms_mono {A B : Finset (Fin m)} (h : A ⊆ B) :
    intervalTerms A ⊆ intervalTerms B := by
  intro I hI
  obtain ⟨hSub, hCard, hInterval⟩ := (mem_intervalTerms I A).mp hI
  exact (mem_intervalTerms I B).mpr ⟨hSub.trans h, hCard, hInterval⟩

/-- Every tree point has the prescribed total and satisfies every slack
inequality, since intervals contained in a set charge one of its own gaps. -/
theorem treePoint_mem_region (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 ≤ c I)
    {T : Tree m} (hT : OrderedOn T Finset.univ) :
    treePoint c T ∈ kinematicRegion c := by
  constructor
  · apply (mem_slice _ _).mpr
    rw [sum_treePoint, scale]
    apply Finset.sum_congr rfl
    intro I hI
    obtain ⟨a, _, hp⟩ := pivot_exists_global hT hI
    simp [charge,hp]
  · intro S _ _ _
    unfold slack
    rw [sub_nonneg, sum_treePoint]
    calc
      _ = ∑ I ∈ intervalTerms S, charge c T S I := by
        apply Finset.sum_congr rfl
        intro I hI
        obtain ⟨a, ha, hp⟩ := pivot_exists_global hT (intervalTerms_mono (Finset.subset_univ _) hI)
        have hSa := ((mem_intervalTerms _ _).mp hI).1 ha
        simp [charge,hp,hSa]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (intervalTerms_mono (Finset.subset_univ _))
        intro I hI _
        cases hp : T.pivot I with
        | none => simp [charge,hp]
        | some a =>
          by_cases hS : a ∈ S <;> simp [charge,hp,hS,hc I hI]

/-- The subtree intervals of a tree point all have zero slack. -/
theorem treePoint_slack_subtree (c : Finset (Fin m) → ℝ)
    {T : Tree m} (hT : OrderedOn T Finset.univ) {J : Finset (Fin m)}
    (hJ : J ∈ T.subtreeGaps) : slack c (treePoint c T) J = 0 := by
  rw [slack, sum_treePoint, sub_eq_zero]
  have hSub : intervalTerms J ⊆ intervalTerms Finset.univ :=
    intervalTerms_mono (Finset.subset_univ _)
  calc
    _ = ∑ I ∈ intervalTerms J, charge c T J I := by
      symm
      apply Finset.sum_subset hSub
      intro I hI hNot
      obtain ⟨hSubI, hCard, hInterval⟩ := (mem_intervalTerms _ _).mp hI
      obtain ⟨a, _, hp⟩ := pivot_exists_global hT hI
      have hNo : a ∉ J := fun ha =>
        hNot ((mem_intervalTerms _ _).mpr
          ⟨(hT.pivot_mem_subtree_iff (interval_univ m) hInterval hSubI hp hJ).mp ha,
            hCard,hInterval⟩)
      simp [charge,hp,hNo]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro I hI
      obtain ⟨a, ha, hp⟩ := pivot_exists_global hT (hSub hI)
      have hIn := ((mem_intervalTerms _ _).mp hI).1 ha
      simp [charge,hp,hIn]

/-- The subtree sums independently determine the coordinates of an ordered
tree's gap set. -/
theorem OrderedOn.eq_on_of_subtree_slacks (c : Finset (Fin m) → ℝ)
    {T : Tree m} {S : Finset (Fin m)} (hT : OrderedOn T S)
    (y z : Fin m → ℝ) (hEqual : ∀ J ∈ T.subtreeGaps, slack c y J = slack c z J) :
    ∀ a ∈ S, y a = z a := by
  induction T generalizing S with
  | tip =>
    change S = ∅ at hT
    intro a ha
    exact (Finset.notMem_empty a (hT ▸ ha)).elim
  | node b L R ihL ihR =>
    have hTop := hEqual S (hT.gaps_mem_subtreeGaps ⟨b,hT.1⟩)
    obtain ⟨hb,hL,hR⟩ := hT
    have hEL := ihL hL (fun J hJ => hEqual J (Finset.mem_insert_of_mem (Finset.mem_union_left _ hJ)))
    have hER := ihR hR (fun J hJ => hEqual J (Finset.mem_insert_of_mem (Finset.mem_union_right _ hJ)))
    have hsL := Finset.sum_congr (s₁ := left S b) rfl hEL
    have hsR := Finset.sum_congr (s₁ := right S b) rfl hER
    have hSplit : insert b (left S b ∪ right S b) = S := by
      rw [← erase_eq_split, Finset.insert_erase hb]
    have hOut : b ∉ left S b ∪ right S b := by simp [left,right]
    have expand (f : Fin m → ℝ) :
        ∑ a ∈ S, f a = f b + ((∑ a ∈ left S b, f a) + ∑ a ∈ right S b, f a) := by
      conv_lhs => rw [← hSplit]
      rw [Finset.sum_insert hOut, Finset.sum_union (split_separated S b).1]
    intro a ha
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hEL _ (Finset.mem_filter.mpr ⟨ha,hlt⟩)
    · unfold slack at hTop
      rw [expand y, expand z, hsL, hsR] at hTop
      linarith only [hTop]
    · exact hER _ (Finset.mem_filter.mpr ⟨ha,hgt⟩)

private theorem incompatible_cross_splits {S : Finset (Fin m)} (hS : Interval S)
    {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ¬ Compatible (right S a) (left S b) := by
  have hLeft : a ∈ left S b := Finset.mem_filter.mpr ⟨ha,hab⟩
  have hRight : b ∈ right S a := Finset.mem_filter.mpr ⟨hb,hab⟩
  have hNoLeft : b ∉ left S b := by simp [left]
  have hNoRight : a ∉ right S a := by simp [right]
  rintro (hSub | hSub | hSep)
  · exact hNoLeft (hSub hRight)
  · exact hNoRight (hSub hLeft)
  · have hCover : S ⊆ right S a ∪ left S b := by
      intro x hx
      rcases lt_or_ge a x with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h.trans_lt hab⟩)
    rcases interval_subset_split hS hCover hSep with h | h
    · exact hNoRight (h ha)
    · exact hNoLeft (h hb)

/-- If two ordered trees have jointly compatible subtree sets, their root gaps
and all their branches coincide. -/
theorem eq_of_cross_compatible {T U : Tree m} {S : Finset (Fin m)}
    (hT : OrderedOn T S) (hU : OrderedOn U S) (hS : Interval S)
    (hCross : ∀ I ∈ T.subtreeGaps, ∀ J ∈ U.subtreeGaps, Compatible I J) :
    T = U := by
  induction T generalizing U S with
  | tip =>
    have hEmpty : S = ∅ := hT
    cases U with
    | tip => rfl
    | node b L R =>
      exact (Finset.notMem_empty b (hEmpty ▸ hU.1)).elim
  | node a L R ihL ihR =>
    obtain ⟨ha,hL,hR⟩ := hT
    cases U with
    | tip =>
      have hEmpty : S = ∅ := hU
      exact (Finset.notMem_empty a (hEmpty ▸ ha)).elim
    | node b L' R' =>
      obtain ⟨hb,hL',hR'⟩ := hU
      have subL (I : Finset (Fin m)) (hI : I ∈ L.subtreeGaps) :
          I ∈ (Tree.node a L R).subtreeGaps :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ hI)
      have subR (I : Finset (Fin m)) (hI : I ∈ R.subtreeGaps) :
          I ∈ (Tree.node a L R).subtreeGaps :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ hI)
      have subL' (I : Finset (Fin m)) (hI : I ∈ L'.subtreeGaps) :
          I ∈ (Tree.node b L' R').subtreeGaps :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ hI)
      have subR' (I : Finset (Fin m)) (hI : I ∈ R'.subtreeGaps) :
          I ∈ (Tree.node b L' R').subtreeGaps :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ hI)
      have rootEq : a = b := by
        apply le_antisymm
        · apply le_of_not_gt
          intro hba
          have hl : (left S a).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb,hba⟩⟩
          have hr : (right S b).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hba⟩⟩
          have hc := hCross _ (subL _ (hL.gaps_mem_subtreeGaps hl)) _
            (subR' _ (hR'.gaps_mem_subtreeGaps hr))
          exact incompatible_cross_splits hS hb ha hba hc.symm
        · apply le_of_not_gt
          intro hab
          have hl : (left S b).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hab⟩⟩
          have hr : (right S a).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb,hab⟩⟩
          have hc := hCross _ (subR _ (hR.gaps_mem_subtreeGaps hr)) _
            (subL' _ (hL'.gaps_mem_subtreeGaps hl))
          exact incompatible_cross_splits hS ha hb hab hc
      subst b
      have hEqL := ihL hL hL' (hS.left a) (fun I hI J hJ => hCross I (subL I hI) J (subL' J hJ))
      have hEqR := ihR hR hR' (hS.right a) (fun I hI J hJ => hCross I (subR I hI) J (subR' J hJ))
      rw [hEqL, hEqR]

/-- The tree point is an extreme point of the actual positive interval region.
Its binding subtree equations determine its coordinates uniquely. -/
theorem treePoint_extreme (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 ≤ c I)
    {T : Tree m} (hT : OrderedOn T Finset.univ) :
    treePoint c T ∈ (kinematicRegion c).extremePoints ℝ := by
  have hY := treePoint_mem_region c hc hT
  refine ⟨hY, ?_⟩
  intro x hx z hz hSegment
  have hFace : x ∈ activeFace c (treePoint c T) :=
    (activeFace_isExtreme c (treePoint c T)).left_mem_of_mem_openSegment hx hz
      ⟨hY, fun _ _ _ _ h => h⟩ hSegment
  apply funext
  intro a
  apply hT.eq_on_of_subtree_slacks c x (treePoint c T) _ a (Finset.mem_univ _)
  intro J hJ
  have hZero := treePoint_slack_subtree c hT hJ
  have ⟨hNonempty, _, hInterval⟩ := hT.mem_subtreeGaps (interval_univ m) hJ
  rw [hZero]
  by_cases he : J = Finset.univ
  · rw [he, slack_full c x ((mem_slice _ _).mp hx.1)]
  · exact hFace.2 J hNonempty he hInterval hZero

/-- Distinct ordered trees give distinct points for strictly positive fixed weights. -/
theorem treePoint_injOn (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    Set.InjOn (treePoint c) (trees (Finset.univ : Finset (Fin m)) : Set (Tree m)) := by
  intro T hT U hU hEq
  have hT' := (mem_trees _ _).mp hT
  have hU' := (mem_trees _ _).mp hU
  refine eq_of_cross_compatible hT' hU' (interval_univ m) ?_
  intro I hI J hJ
  have hIT := (hT'.mem_subtreeGaps (interval_univ m) hI).2.2
  have hJU := (hU'.mem_subtreeGaps (interval_univ m) hJ).2.2
  have hZeroJ : slack c (treePoint c T) J = 0 := by
    rw [hEq]
    exact treePoint_slack_subtree c hU' hJ
  exact compatible_of_tight c hc (treePoint_mem_region c (fun I hI => (hc I hI).le) hT')
    hIT hJU (treePoint_slack_subtree c hT' hI) hZeroJ

/-- Every extreme point of the positive interval region is the point of a tree.
Extend its tight intervals to subtree sets, then use the minimal active face. -/
theorem exists_tree_of_extreme (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {y : Fin m → ℝ} (hy : y ∈ (kinematicRegion c).extremePoints ℝ) :
    ∃ T ∈ trees (Finset.univ : Finset (Fin m)), treePoint c T = y := by
  classical
  let F := (Finset.univ : Finset (Fin m)).powerset.filter fun I =>
    I.Nonempty ∧ Interval I ∧ slack c y I = 0
  have memF (I : Finset (Fin m)) : I ∈ F ↔ I.Nonempty ∧ Interval I ∧ slack c y I = 0 := by
    simp [F]
  have hC (A : Finset (Fin m)) (hA : A ∈ F) (B : Finset (Fin m)) (hB : B ∈ F) :
      Compatible A B := by
    obtain ⟨_, hIA, hZA⟩ := (memF A).mp hA
    obtain ⟨_, hIB, hZB⟩ := (memF B).mp hB
    exact compatible_of_tight c hc hy.1 hIA hIB hZA hZB
  obtain ⟨T,hT,hSub⟩ := exists_tree_extending_tubes Finset.univ (interval_univ m) F
    (fun I hI => ⟨((memF I).mp hI).1, Finset.subset_univ _, ((memF I).mp hI).2.1⟩) hC
  have hPt : treePoint c T ∈ activeFace c y := by
    refine ⟨treePoint_mem_region c (fun I hI => (hc I hI).le) hT, ?_⟩
    intro I hI _ hInterval hZero
    exact treePoint_slack_subtree c hT (hSub ((memF I).mpr ⟨hI,hInterval,hZero⟩))
  obtain ⟨w,hw,hSegment⟩ := anchor_openSegment c hm hc hy.1 hPt
  exact ⟨T,(mem_trees _ _).mpr hT,hy.2 hPt.1 hw hSegment⟩

/-- The actual geometric vertices are exactly the independent planar-tree points. -/
theorem extremePoints_eq_treePoint_image (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    (kinematicRegion c).extremePoints ℝ =
      treePoint c '' (trees (Finset.univ : Finset (Fin m)) : Set (Tree m)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨T,hT,he⟩ := exists_tree_of_extreme c hm hc hy
    exact ⟨T,hT,he⟩
  · rintro ⟨T,hT,rfl⟩
    exact treePoint_extreme c (fun I hI => (hc I hI).le) ((mem_trees _ _).mp hT)

/-- The positive interval polytope has the Catalan number of geometric vertices. -/
theorem extremePoints_ncard_catalan (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ((kinematicRegion c).extremePoints ℝ).ncard = catalan m := by
  classical
  rw [extremePoints_eq_treePoint_image c hm hc, ← Finset.coe_image, Set.ncard_coe_finset,
      Finset.card_image_of_injOn (treePoint_injOn c hc), univ_trees_card_catalan]

end MarkovScattering.WordPlanarTrees
