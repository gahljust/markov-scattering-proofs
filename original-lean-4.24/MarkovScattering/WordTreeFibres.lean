import MarkovScattering.WordPlanarTrees

open scoped BigOperators

namespace MarkovScattering.WordTreeFibres

open WordChain WordGeometry WordPlanarTrees

variable {m : ℕ}

private def before (a : Fin m) (l : List (Fin m)) : List (Fin m) :=
  l.filter fun x => decide (x < a)

private def after (a : Fin m) (l : List (Fin m)) : List (Fin m) :=
  l.filter fun x => decide (a < x)

/-- The last chronological letter is the root. Restrict the remaining order to
the gaps on each side and repeat to recover the two planar branches. -/
def treeOfOrder : List (Fin m) → Tree m
  | [] => .tip
  | a :: t => .node a (treeOfOrder (before a t)) (treeOfOrder (after a t))
termination_by l => l.length
decreasing_by
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem cons_mem_orders {a : Fin m} {t : List (Fin m)} {S : Finset (Fin m)} :
    a :: t ∈ orders S ↔ a ∈ S ∧ t ∈ orders (S.erase a) := by
  rw [mem_orders, mem_orders, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hna, hnt⟩, hs⟩
    have ha : a ∈ S := by rw [← hs]; simp
    exact ⟨ha, hnt, by rw [← hs, Finset.erase_insert (fun h => hna (List.mem_toFinset.mp h))]⟩
  · rintro ⟨ha, hnt, ht⟩
    refine ⟨⟨?_, hnt⟩, by rw [ht, Finset.insert_erase ha]⟩
    intro hm
    have hat : a ∈ t.toFinset := List.mem_toFinset.mpr hm
    rw [ht] at hat
    exact Finset.notMem_erase a S hat

private theorem before_mem_orders {a : Fin m} {t : List (Fin m)} {S : Finset (Fin m)}
    (ht : t ∈ orders (S.erase a)) : before a t ∈ orders (left S a) := by
  obtain ⟨hn, hS⟩ := (mem_orders _ _).mp ht
  apply (mem_orders _ _).mpr
  refine ⟨hn.filter _, ?_⟩
  ext x
  simp only [before, left, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
  have hx : x ∈ t ↔ x ∈ S.erase a := by rw [← hS, List.mem_toFinset]
  rw [hx, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hxS⟩, hxa⟩ => ⟨hxS, hxa⟩,
    fun ⟨hxS, hxa⟩ => ⟨⟨ne_of_lt hxa, hxS⟩, hxa⟩⟩

private theorem after_mem_orders {a : Fin m} {t : List (Fin m)} {S : Finset (Fin m)}
    (ht : t ∈ orders (S.erase a)) : after a t ∈ orders (right S a) := by
  obtain ⟨hn, hS⟩ := (mem_orders _ _).mp ht
  apply (mem_orders _ _).mpr
  refine ⟨hn.filter _, ?_⟩
  ext x
  simp only [after, right, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
  have hx : x ∈ t ↔ x ∈ S.erase a := by rw [← hS, List.mem_toFinset]
  rw [hx, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hxS⟩, hax⟩ => ⟨hxS, hax⟩,
    fun ⟨hxS, hax⟩ => ⟨⟨ne_of_gt hax, hxS⟩, hax⟩⟩

theorem treeOfOrder_orderedOn {l : List (Fin m)} {S : Finset (Fin m)} (hl : l ∈ orders S) :
    OrderedOn (treeOfOrder l) S := by
  cases l with
  | nil =>
    rw [treeOfOrder]
    simpa [OrderedOn] using ((mem_orders _ _).mp hl).2.symm
  | cons a t =>
    obtain ⟨ha, ht⟩ := cons_mem_orders.mp hl
    rw [treeOfOrder]
    exact ⟨ha, treeOfOrder_orderedOn (before_mem_orders ht),
      treeOfOrder_orderedOn (after_mem_orders ht)⟩
termination_by l.length
decreasing_by
  all_goals
    subst_vars
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The complete orders giving a particular tree under the last-letter rule. -/
noncomputable def fibre (T : Tree m) : Finset (List (Fin m)) := by
  classical
  exact (orders T.gaps).filter fun l => treeOfOrder l = T

theorem mem_fibre {T : Tree m} {S : Finset (Fin m)} (hT : OrderedOn T S) (l : List (Fin m)) :
    l ∈ fibre T ↔ l ∈ orders S ∧ treeOfOrder l = T := by
  classical
  simp [fibre, hT.gaps]

@[simp] theorem fibre_tip : fibre (Tree.tip : Tree m) = {[]} := by
  classical
  simp [fibre, Tree.gaps, orders, List.permutations_nil, treeOfOrder]

private theorem shuffle_restrictions {S : Finset (Fin m)} {a : Fin m} {u v t : List (Fin m)}
    (ht : t ∈ orders (S.erase a)) (hu : u ∈ orders (left S a))
    (hv : v ∈ orders (right S a)) (hmerge : t ∈ shuffles u v) :
    before a t = u ∧ after a t = v := by
  obtain ⟨hl, hr⟩ := filters_of_orders _ _ (split_separated S a).1 hu hv hmerge
  have hMem : ∀ x ∈ t, x ∈ S ∧ x ≠ a := by
    intro x hx
    have hx' := List.mem_toFinset.mpr hx
    rw [((mem_orders _ _).mp ht).2, Finset.mem_erase] at hx'
    exact hx'.symm
  constructor
  · refine Eq.trans (List.filter_congr ?_) hl
    intro x hx
    change decide (x < a) = decide (x ∈ left S a)
    simp [left, (hMem x hx).1]
  · refine Eq.trans (List.filter_congr ?_) hr
    intro x hx
    change decide (a < x) = !decide (x ∈ left S a)
    have hne := (hMem x hx).2
    rcases lt_or_gt_of_ne hne with hxa | hax
    · simp [left, (hMem x hx).1, hxa, not_lt_of_ge hxa.le]
    · simp [left, (hMem x hx).1, hax, not_lt_of_ge hax.le]

private theorem fibre_node {a : Fin m} {L R : Tree m} {S : Finset (Fin m)}
    (h : OrderedOn (.node a L R) S) :
    fibre (.node a L R) =
      (((fibre L) ×ˢ (fibre R)).biUnion fun uv => shuffles uv.1 uv.2).map (prependLetter a) := by
  have ⟨_, hL, hR⟩ := h
  ext l
  rw [mem_fibre h, Finset.mem_map]
  constructor
  · rintro ⟨hl, ht⟩
    cases l with
    | nil => rw [treeOfOrder] at ht; cases ht
    | cons b t =>
      rw [treeOfOrder] at ht
      obtain ⟨rfl, hleft, hright⟩ := Tree.node.inj ht
      obtain ⟨_, horder⟩ := cons_mem_orders.mp hl
      have ht' := horder
      rw [erase_eq_split, orders_union_eq _ _ (split_separated S b).1] at ht'
      obtain ⟨⟨u, v⟩, huv, hmerge⟩ := Finset.mem_biUnion.mp ht'
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      obtain ⟨hU, hV⟩ := shuffle_restrictions horder hu hv hmerge
      exact ⟨t, Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr
        ⟨(mem_fibre hL _).mpr ⟨hu, hU ▸ hleft⟩, (mem_fibre hR _).mpr ⟨hv, hV ▸ hright⟩⟩,
        hmerge⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨⟨u, v⟩, huv, hmerge⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨hu, hL'⟩ := (mem_fibre hL _).mp hu
    obtain ⟨hv, hR'⟩ := (mem_fibre hR _).mp hv
    have ht' : t ∈ orders (S.erase a) := by
      rw [erase_eq_split, orders_union_eq _ _ (split_separated S a).1]
      exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, hmerge⟩
    obtain ⟨hU, hV⟩ := shuffle_restrictions ht' hu hv hmerge
    exact ⟨cons_mem_orders.mpr ⟨h.1, ht'⟩, by
      rw [show prependLetter a t = a :: t from rfl, treeOfOrder, hU, hV, hL', hR']⟩

section Weights

variable {K : Type*} [Field K]

private theorem sum_fibre_tails {a : Fin m} {L R : Tree m} {S : Finset (Fin m)}
    (h : OrderedOn (.node a L R) S) (f : List (Fin m) → K) :
    (∑ l ∈ fibre (.node a L R), f l.tail) =
      ∑ u ∈ fibre L, ∑ v ∈ fibre R, ∑ t ∈ shuffles u v, f t := by
  rw [fibre_node h, Finset.sum_map, Finset.sum_biUnion, Finset.sum_product]
  · rfl
  · obtain ⟨_, hL, hR⟩ := h
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro l hl hl'
    obtain ⟨hpL, hpR⟩ := Finset.mem_product.mp hp
    obtain ⟨hqL, hqR⟩ := Finset.mem_product.mp hq
    obtain ⟨hpl, hpr⟩ := filters_of_orders _ _ (split_separated S a).1
      ((mem_fibre hL _).mp hpL).1 ((mem_fibre hR _).mp hpR).1 hl
    obtain ⟨hql, hqr⟩ := filters_of_orders _ _ (split_separated S a).1
      ((mem_fibre hL _).mp hqL).1 ((mem_fibre hR _).mp hqR).1 hl'
    exact hne (Prod.ext (hpl.symm.trans hql) (hpr.symm.trans hqr))

private theorem sum_fibre_tails_split (D : Finset (Fin m) → K)
    {a : Fin m} {L R : Tree m} {S : Finset (Fin m)} (h : OrderedOn (.node a L R) S)
    (hadd : AdditiveOn (lineGraph m) D S) (hnz : NonzeroOn D (S.erase a)) :
    (∑ l ∈ fibre (.node a L R), orderWeight D l.tail) =
      (∑ u ∈ fibre L, orderWeight D u) * ∑ v ∈ fibre R, orderWeight D v := by
  rw [sum_fibre_tails h, Finset.sum_mul]
  obtain ⟨_, hL, hR⟩ := h
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hu' := ((mem_orders _ _).mp ((mem_fibre hL _).mp hu).1).2
  have hv' := ((mem_orders _ _).mp ((mem_fibre hR _).mp hv).1).2
  have hs := split_separated S a
  apply sum_shuffles_orderWeight D u v hadd.empty
  · simpa only [hu', hv'] using hs.1
  · intro A hA B hB
    rw [hu'] at hA
    rw [hv'] at hB
    have hAB : A ∪ B ⊆ S.erase a := by
      rw [erase_eq_split]
      exact Finset.union_subset_union hA hB
    exact hadd (hAB.trans (Finset.erase_subset _ _)) ⟨hs.1.mono hA hB,
      fun x hx y hy => hs.2 x (hA hx) y (hB hy)⟩
  · intro A hA B hB hne
    rw [hu'] at hA
    rw [hv'] at hB
    apply hnz _ hne
    rw [erase_eq_split]
    exact Finset.union_subset_union hA hB

private theorem fibre_weight_cons (D : Finset (Fin m) → K) {a : Fin m} {L R : Tree m}
    {S : Finset (Fin m)} (h : OrderedOn (.node a L R) S)
    (l : List (Fin m)) (hl : l ∈ fibre (.node a L R)) :
    orderWeight D l = (D S)⁻¹ * orderWeight D l.tail := by
  obtain ⟨hl, ht⟩ := (mem_fibre h l).mp hl
  cases l with
  | nil => rw [treeOfOrder] at ht; cases ht
  | cons b t => rw [orderWeight, ((mem_orders _ _).mp hl).2]; rfl

/-- All complete orders of an attached branch contribute its propagator product. -/
theorem sum_fibre_branch (D : Finset (Fin m) → K) {T : Tree m} {S : Finset (Fin m)}
    (hT : OrderedOn T S) (hadd : AdditiveOn (lineGraph m) D S) (hnz : NonzeroOn D S) :
    ∑ l ∈ fibre T, orderWeight D l = branchWeight D T := by
  induction T generalizing S with
  | tip => simp [branchWeight, orderWeight]
  | node a L R ihL ihR =>
    obtain ⟨ha, hL, hR⟩ := hT
    calc
      _ = ∑ l ∈ fibre (.node a L R), (D S)⁻¹ * orderWeight D l.tail :=
        Finset.sum_congr rfl (fibre_weight_cons D ⟨ha, hL, hR⟩)
      _ = _ := by
        rw [← Finset.mul_sum, sum_fibre_tails_split D ⟨ha, hL, hR⟩ hadd
          (hnz.mono (Finset.erase_subset _ _))]
        have hLS := (left_ssubset ha).1
        have hRS := (right_ssubset ha).1
        rw [ihL hL (hadd.mono hLS) (hnz.mono hLS),
          ihR hR (hadd.mono hRS) (hnz.mono hRS)]
        rw [branchWeight, (show OrderedOn (.node a L R) S from ⟨ha, hL, hR⟩).gaps, mul_assoc]

/-- All complete orders giving a particular planar diagram collectively
contribute its propagator product with coefficient one. -/
theorem sum_fibre_diagram (D : Finset (Fin m) → K) {T : Tree m} {S : Finset (Fin m)}
    (hT : OrderedOn T S) (hadd : AdditiveOn (lineGraph m) D S)
    (hnz : ∀ ⦃U : Finset (Fin m)⦄, U ⊂ S → U.Nonempty → D U ≠ 0) :
    ∑ l ∈ fibre T, orderWeight D l.tail = diagramWeight D T := by
  cases T with
  | tip => simp [diagramWeight, orderWeight]
  | node a L R =>
    obtain ⟨ha, hL, hR⟩ := hT
    have hnzSplit : NonzeroOn D (S.erase a) := fun _ hU =>
      hnz (Finset.ssubset_of_subset_of_ssubset hU (Finset.erase_ssubset ha))
    have hLS := left_ssubset ha
    have hRS := right_ssubset ha
    rw [sum_fibre_tails_split D ⟨ha, hL, hR⟩ hadd hnzSplit, diagramWeight]
    rw [sum_fibre_branch D hL (hadd.mono hLS.1)
      (fun _ hU => hnz (Finset.ssubset_of_subset_of_ssubset hU hLS)),
      sum_fibre_branch D hR (hadd.mono hRS.1)
      (fun _ hU => hnz (Finset.ssubset_of_subset_of_ssubset hU hRS))]

end Weights

/-- Complete a maximal word by adding its unique missing gap as the final
chronological letter. -/
noncomputable def fullOrderOfLeaf (w : State m) (hw : leaf w) : List (Fin m) :=
  Classical.choose (exists_full_order w hw)

theorem fullOrderOfLeaf_mem (w : State m) (hw : leaf w) :
    fullOrderOfLeaf w hw ∈ orders Finset.univ :=
  (Classical.choose_spec (exists_full_order w hw)).1

theorem fullOrderOfLeaf_tail (w : State m) (hw : leaf w) :
    (fullOrderOfLeaf w hw).tail = w.val :=
  (Classical.choose_spec (exists_full_order w hw)).2

/-- The planar diagram distinguished by a maximal word. -/
noncomputable def treeOfLeaf (w : State m) (hw : leaf w) : Tree m :=
  treeOfOrder (fullOrderOfLeaf w hw)

theorem treeOfLeaf_mem_trees (w : State m) (hw : leaf w) :
    treeOfLeaf w hw ∈ trees Finset.univ :=
  (mem_trees _ _).mpr (treeOfOrder_orderedOn (fullOrderOfLeaf_mem w hw))

/-- The maximal words distinguished by a specified planar diagram. -/
noncomputable def leavesFor (T : Tree m) : Finset (State m) := by
  classical
  exact (leaves m).filter fun w => ∃ hw : leaf w, treeOfLeaf w hw = T

theorem mem_leavesFor (T : Tree m) (w : State m) :
    w ∈ leavesFor T ↔ ∃ hw : leaf w, treeOfLeaf w hw = T := by
  classical
  simp only [leavesFor, Finset.mem_filter, mem_leaves]
  exact ⟨And.right, fun h => ⟨h.choose, h⟩⟩

theorem leavesFor_subset (T : Tree m) : leavesFor T ⊆ leaves m := by
  classical
  exact Finset.filter_subset _ _

theorem leavesFor_disjoint {T U : Tree m} (h : T ≠ U) :
    Disjoint (leavesFor T) (leavesFor U) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  obtain ⟨hl, ht⟩ := (mem_leavesFor _ _).mp hw
  obtain ⟨_, hu⟩ := (mem_leavesFor _ _).mp hw'
  exact h (ht.symm.trans hu)

theorem leaves_eq_union :
    leaves m = (trees (Finset.univ : Finset (Fin m))).biUnion leavesFor := by
  ext w
  constructor
  · intro hw
    let hl := (mem_leaves w).mp hw
    exact Finset.mem_biUnion.mpr ⟨treeOfLeaf w hl, treeOfLeaf_mem_trees w hl,
      (mem_leavesFor _ _).mpr ⟨hl, rfl⟩⟩
  · intro hw
    obtain ⟨T, _, h⟩ := Finset.mem_biUnion.mp hw
    exact leavesFor_subset T h

section LeafMass

variable {K : Type*} [Field K]

/-- A diagram's leaf fibre has its propagator product as mass, with the
common scale factor shared by all maximal words. -/
theorem sum_fibre_leaf_mass (D : Finset (Fin m) → K) (C : K) (hm : 0 < m) (T : Tree m)
    (hT : T ∈ trees (Finset.univ : Finset (Fin m)))
    (hadd : AdditiveOn (lineGraph m) D Finset.univ)
    (hnz : ∀ ⦃U : Finset (Fin m)⦄, U ⊂ Finset.univ → U.Nonempty → D U ≠ 0) :
    (∑ w ∈ leavesFor T, mass D C w) = C ^ (m - 1) * diagramWeight D T := by
  have hOrd := (mem_trees _ _).mp hT
  rw [← sum_fibre_diagram D hOrd hadd hnz, Finset.mul_sum]
  symm
  let descend (l : List (Fin m)) (hl : l ∈ fibre T) : State m :=
    dropLast hm l ((mem_fibre hOrd l).mp hl).1
  have mem (l : List (Fin m)) (hl : l ∈ fibre T) : descend l hl ∈ leavesFor T := by
    obtain ⟨hl', htree⟩ := (mem_fibre hOrd l).mp hl
    let hleaf := dropLast_leaf hm l hl'
    refine (mem_leavesFor _ _).mpr ⟨hleaf, ?_⟩
    have hEq : fullOrderOfLeaf (descend l hl) hleaf = l :=
      full_order_ext (fullOrderOfLeaf_mem _ _) hl' (fullOrderOfLeaf_tail _ _)
    simpa only [treeOfLeaf, hEq] using htree
  refine Finset.sum_bij descend mem ?_ ?_ ?_
  · intro l hl l' hl' heq
    exact full_order_ext ((mem_fibre hOrd l).mp hl).1 ((mem_fibre hOrd l').mp hl').1
      (congrArg Subtype.val heq)
  · intro w hw
    obtain ⟨hleaf, htree⟩ := (mem_leavesFor _ _).mp hw
    refine ⟨fullOrderOfLeaf w hleaf, (mem_fibre hOrd _).mpr
      ⟨fullOrderOfLeaf_mem w hleaf, htree⟩, ?_⟩
    exact Subtype.ext (fullOrderOfLeaf_tail w hleaf)
  · intro l hl
    rw [mass_scale]
    exact congrArg (fun k : ℕ => C ^ k * orderWeight D l.tail)
      (dropLast_leaf hm l ((mem_fibre hOrd l).mp hl).1).symm

/-- Any selection of diagrams corresponds to disjoint leaf fibres with the
sum of their individual masses. -/
theorem sum_selected_leaf_mass (D : Finset (Fin m) → K) (C : K) (hm : 0 < m)
    (S : Finset (Tree m)) (hS : S ⊆ trees (Finset.univ : Finset (Fin m)))
    (hadd : AdditiveOn (lineGraph m) D Finset.univ)
    (hnz : ∀ ⦃U : Finset (Fin m)⦄, U ⊂ Finset.univ → U.Nonempty → D U ≠ 0) :
    (∑ w ∈ S.biUnion leavesFor, mass D C w) =
      C ^ (m - 1) * ∑ T ∈ S, diagramWeight D T := by
  rw [Finset.sum_biUnion, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro T hT
    exact sum_fibre_leaf_mass D C hm T (hS hT) hadd hnz
  · intro T _ U _ hn
    exact leavesFor_disjoint hn

end LeafMass

end MarkovScattering.WordTreeFibres
