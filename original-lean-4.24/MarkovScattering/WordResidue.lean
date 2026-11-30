import MarkovScattering.Orderings
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace MarkovScattering.WordResidue

variable {V K : Type*} [DecidableEq V] [Field K]

/-- The nonempty prefix sets, listed backwards to match the representation of orders. -/
def prefixSets : List V → List (Finset V)
  | [] => []
  | a :: t => (a :: t).toFinset :: prefixSets t

theorem mem_prefixSets {S : Finset V} {l : List V} :
    S ∈ prefixSets l ↔ ∃ a b : List V, a ++ b = l ∧ b ≠ [] ∧ b.toFinset = S := by
  induction l with
  | nil =>
    simp only [prefixSets, List.not_mem_nil, false_iff]
    rintro ⟨a, b, he, hn, _⟩
    exact hn (List.append_eq_nil_iff.mp he).2
  | cons x t ih =>
    simp only [prefixSets, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨a, b, he, hn, hS⟩)
      · exact ⟨[], x :: t, rfl, List.cons_ne_nil _ _, h.symm⟩
      · exact ⟨x :: a, b, congrArg (List.cons x) he, hn, hS⟩
    · rintro ⟨a, b, he, hn, hS⟩
      cases a with
      | nil =>
        change b = x :: t at he
        rw [he] at hS
        exact Or.inl hS.symm
      | cons y a => exact Or.inr ⟨a, b, (List.cons.inj he).2, hn, hS⟩

theorem prefixSets_subset {S : Finset V} {l : List V} (hS : S ∈ prefixSets l) :
    S.Nonempty ∧ S ⊆ l.toFinset := by
  obtain ⟨a, b, h, hn, he⟩ := mem_prefixSets.mp hS
  rw [← h, ← he, List.toFinset_append]
  have hb : b.toFinset.Nonempty := by
    cases b with
    | nil => exact (hn rfl).elim
    | cons x t => exact ⟨x, by simp⟩
  exact ⟨hb, Finset.subset_union_right⟩

theorem prefixSets_nodup {l : List V} (hl : l.Nodup) : (prefixSets l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hl
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht⟩
    intro h
    exact ha (List.mem_toFinset.mp ((prefixSets_subset h).2 (by simp)))

theorem prefixSets_append (u v : List V) :
    prefixSets (u ++ v) = ((prefixSets u).map fun A => A ∪ v.toFinset) ++ prefixSets v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, prefixSets, List.map_cons, List.toFinset_cons,
      List.toFinset_append, Finset.insert_union, ih]

theorem orderWeight_eq_prod (D : Finset V → K) (l : List V) :
    orderWeight D l = ((prefixSets l).map fun A => (D A)⁻¹).prod := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [orderWeight, prefixSets, List.map_cons, List.prod_cons, ih]

/-- The product with the selected channel's reciprocal suppressed. -/
def regularWeight (D : Finset V → K) (J : Finset V) (l : List V) : K :=
  (((prefixSets l).filter fun A => decide (A ≠ J)).map fun A => (D A)⁻¹).prod

private theorem eq_prod_without (D : Finset V → K) (J : Finset V) (p : List (Finset V))
    (h : J ∉ p) :
    (((p.filter fun A => decide (A ≠ J)).map fun A => (D A)⁻¹).prod) =
      (p.map fun A => (D A)⁻¹).prod := by
  have hEq : p.filter (fun A => decide (A ≠ J)) = p := List.filter_eq_self.mpr (by
    intro A ha
    have hne : A ≠ J := fun he => h (he ▸ ha)
    exact decide_eq_true hne)
  rw [hEq]

private theorem head_not_prefixSets {a : V} {t : List V} (hn : (a :: t).Nodup) :
    (a :: t).toFinset ∉ prefixSets t := by
  exact (List.nodup_cons.mp (prefixSets_nodup hn)).1

theorem regularWeight_eq_orderWeight (D : Finset V → K) (J : Finset V) (l : List V)
    (h : J ∉ prefixSets l) : regularWeight D J l = orderWeight D l := by
  rw [regularWeight, orderWeight_eq_prod, eq_prod_without _ _ _ h]

theorem regularWeight_full (D : Finset V → K) (l : List V) (hn : l.Nodup) :
    regularWeight D l.toFinset l = orderWeight D l.tail := by
  cases l with
  | nil => rfl
  | cons a t =>
    have h : (a :: t).toFinset ∉ prefixSets t := head_not_prefixSets hn
    unfold regularWeight
    simp only [prefixSets, List.filter_cons, ne_self_iff_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, List.tail_cons]
    rw [eq_prod_without _ _ _ h, orderWeight_eq_prod]

theorem channel_mul_orderWeight (D : Finset V → K) (J : Finset V) (l : List V)
    (hn : l.Nodup) (hD : D J ≠ 0) :
    D J * orderWeight D l =
      if J ∈ prefixSets l then regularWeight D J l else D J * regularWeight D J l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : (a :: t).toFinset = J
    · have hMem : J ∈ prefixSets (a :: t) := by simp [prefixSets, h]
      rw [if_pos hMem, ← h, regularWeight_full D _ hn, orderWeight, ← mul_assoc]
      rw [mul_inv_cancel₀ (h ▸ hD), one_mul]
      rfl
    · have hReg : regularWeight D J (a :: t) =
          (D (a :: t).toFinset)⁻¹ * regularWeight D J t := by
        simp only [regularWeight, prefixSets, List.filter_cons, decide_eq_true h, if_pos,
          List.map_cons, List.prod_cons]
      rw [hReg, orderWeight, mul_left_comm (D J)]
      rw [ih (List.nodup_cons.mp hn).2]
      have hiff : J ∈ prefixSets (a :: t) ↔ J ∈ prefixSets t := by
        simp only [prefixSets, List.mem_cons, Ne.symm h, false_or]
      simp only [hiff]
      split_ifs <;> ac_rfl

/-- The coefficient left by multiplying an ordering sum by the chosen channel
and setting the channel to zero. -/
noncomputable def poleCoefficient (D : Finset V → K) (S J : Finset V) : K := by
  classical
  exact ∑ l ∈ (orders S).filter (fun l => J ∈ prefixSets l.tail), regularWeight D J l.tail

/-- Lower-point data on gaps outside the selected interval. -/
def contractedSlack (D : Finset V → K) (J : Finset V) (A : Finset V) : K :=
  D (A ∪ J)

private theorem regularWeight_append (D : Finset V → K) (u v : List V)
    (hdisj : Disjoint u.toFinset v.toFinset) :
    regularWeight D v.toFinset (u ++ v) =
      orderWeight (contractedSlack D v.toFinset) u * regularWeight D v.toFinset v := by
  have hFilter :
      ((prefixSets u).map (fun A => A ∪ v.toFinset)).filter
        (fun A => decide (A ≠ v.toFinset)) = (prefixSets u).map (fun A => A ∪ v.toFinset) := by
    apply List.filter_eq_self.mpr
    intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
    obtain ⟨hn, hs⟩ := prefixSets_subset hB
    obtain ⟨x, hx⟩ := hn
    apply decide_eq_true
    intro h
    have hx' : x ∈ v.toFinset := h ▸ Finset.mem_union_left _ hx
    exact Finset.disjoint_left.mp hdisj (hs hx) hx'
  simp only [regularWeight, prefixSets_append, List.filter_append, hFilter, List.map_append,
    List.prod_append, List.map_map, orderWeight_eq_prod, contractedSlack, Function.comp_def]

private theorem order_length {S : Finset V} {l : List V} (hl : l ∈ orders S) :
    l.length = S.card := by
  obtain ⟨hn, hs⟩ := (mem_orders _ _).mp hl
  rw [← hs, List.card_toFinset, hn.dedup]

/-- The prefixes relevant to a root ordering sum are nonempty and proper. -/
theorem prefixSets_tail_proper {S A : Finset V} {l : List V}
    (hl : l ∈ orders S) (ha : A ∈ prefixSets l.tail) :
    A.Nonempty ∧ A ⊂ S := by
  cases l with
  | nil => simp [prefixSets] at ha
  | cons a t =>
    obtain ⟨hN, hS⟩ := (mem_orders _ _).mp hl
    obtain ⟨hA, hSub⟩ := prefixSets_subset ha
    refine ⟨hA, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · rw [← hS, List.toFinset_cons]
      exact hSub.trans (fun _ h => Finset.mem_insert_of_mem h)
    · intro he
      have ham : a ∈ S := by rw [← hS]; simp
      exact (List.nodup_cons.mp hN).1 (List.mem_toFinset.mp (hSub (he.symm ▸ ham)))

private theorem orders_nonempty_word {S : Finset V} {l : List V} (hS : S.Nonempty)
    (hl : l ∈ orders S) : l ≠ [] := by
  intro h
  have hLen := order_length hl
  rw [h, List.length_nil] at hLen
  exact (Nat.ne_of_gt (Finset.card_pos.mpr hS)) hLen.symm

omit [DecidableEq V] in
private theorem tail_append_of_ne_nil {u v : List V} (h : u ≠ []) :
    (u ++ v).tail = u.tail ++ v := by
  cases u with
  | nil => exact (h rfl).elim
  | cons a t => rfl

private theorem orders_append_cut {S J : Finset V} (hJ : J.Nonempty) (hproper : J ⊂ S)
    {u v : List V} (hu : u ∈ orders (S \ J)) (hv : v ∈ orders J) :
    u ++ v ∈ (orders S).filter (fun l => J ∈ prefixSets l.tail) := by
  obtain ⟨hnu, hsu⟩ := (mem_orders _ _).mp hu
  obtain ⟨hnv, hsv⟩ := (mem_orders _ _).mp hv
  have hOut : (S \ J).Nonempty := Finset.sdiff_nonempty.mpr hproper.2
  apply Finset.mem_filter.mpr
  constructor
  · apply (mem_orders _ _).mpr
    rw [List.nodup_append', List.toFinset_append, hsu, hsv, Finset.sdiff_union_of_subset hproper.1]
    refine ⟨⟨hnu, hnv, ?_⟩, rfl⟩
    intro a ha hb
    have ha' : a ∈ S \ J := hsu ▸ List.mem_toFinset.mpr ha
    exact (Finset.mem_sdiff.mp ha').2 (hsv ▸ List.mem_toFinset.mpr hb)
  · rw [tail_append_of_ne_nil (orders_nonempty_word hOut hu)]
    exact mem_prefixSets.mpr ⟨u.tail, v, rfl, orders_nonempty_word hJ hv, hsv⟩

private theorem split_orders_cut {S J : Finset V} {l : List V}
    (hl : l ∈ (orders S).filter (fun l => J ∈ prefixSets l.tail)) :
    ∃ u ∈ orders (S \ J), ∃ v ∈ orders J, u ++ v = l := by
  obtain ⟨hOrder, hPrefix⟩ := Finset.mem_filter.mp hl
  cases l with
  | nil => simp [prefixSets] at hPrefix
  | cons a t =>
    obtain ⟨u, v, he, _, hJ⟩ := mem_prefixSets.mp hPrefix
    have hall : (a :: u) ++ v = a :: t := congrArg (List.cons a) he
    obtain ⟨hN, hS⟩ := (mem_orders _ _).mp hOrder
    rw [← hall, List.nodup_append'] at hN
    have hSub : (a :: u).toFinset = S \ J := by
      rw [← hall, List.toFinset_append, hJ] at hS
      ext x
      rw [Finset.mem_sdiff, ← hS, Finset.mem_union]
      constructor
      · intro h
        exact ⟨Or.inl h, fun hX => hN.2.2 (List.mem_toFinset.mp h)
          (List.mem_toFinset.mp (hJ.symm ▸ hX))⟩
      · rintro ⟨hx, hnot⟩
        exact hx.resolve_right hnot
    exact ⟨a :: u, (mem_orders _ _).mpr ⟨hN.1, hSub⟩,
      v, (mem_orders _ _).mpr ⟨hN.2.1, hJ⟩, hall⟩

/-- The scalar coefficient of a single channel factors into the restricted and
contracted proper-prefix sums. The two factors enumerate independent orders on
the channel and on its complement, with the indicated contracted weights. -/
theorem poleCoefficient_eq_product (D : Finset V → K) {S J : Finset V}
    (hJ : J.Nonempty) (hproper : J ⊂ S) :
    poleCoefficient D S J =
      rootOrderSum D J * rootOrderSum (contractedSlack D J) (S \ J) := by
  classical
  unfold poleCoefficient rootOrderSum
  have hOut : (S \ J).Nonempty := Finset.sdiff_nonempty.mpr hproper.2
  calc
    _ = ∑ p ∈ (orders (S \ J)) ×ˢ (orders J),
        orderWeight (contractedSlack D J) p.1.tail * orderWeight D p.2.tail := by
      symm
      refine Finset.sum_bij (fun (p : List V × List V) _ => p.1 ++ p.2)
        (fun p hp => orders_append_cut hJ hproper (Finset.mem_product.mp hp).1
          (Finset.mem_product.mp hp).2) ?_ ?_ ?_
      · intro p hp q hq hEq
        have hLen := (order_length (Finset.mem_product.mp hp).2).trans
          (order_length (Finset.mem_product.mp hq).2).symm
        exact Prod.ext (List.append_inj' hEq hLen).1 (List.append_inj' hEq hLen).2
      · intro l hl
        obtain ⟨u, hu, v, hv, h⟩ := split_orders_cut hl
        exact ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, h⟩
      · intro p hp
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hsu⟩ := (mem_orders _ _).mp hu
        obtain ⟨hnv, hsv⟩ := (mem_orders _ _).mp hv
        have hDisj : Disjoint p.1.tail.toFinset p.2.toFinset := by
          rw [hsv]
          apply Finset.disjoint_left.mpr
          intro a ha hb
          have ha' : a ∈ p.1.toFinset :=
            List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp ha))
          rw [hsu] at ha'
          exact (Finset.mem_sdiff.mp ha').2 hb
        rw [tail_append_of_ne_nil (orders_nonempty_word hOut hu), ← hsv,
          regularWeight_append D _ _ hDisj, regularWeight_full D _ hnv]
    _ = _ := by
      rw [Finset.sum_product, mul_comm, Finset.sum_mul]
      simp only [Finset.mul_sum]

section Relabel

variable {W : Type*} [DecidableEq W]

theorem list_toFinset_map (e : V ↪ W) (l : List V) :
    (l.map e).toFinset = l.toFinset.map e := by
  ext a
  simp [List.mem_toFinset, List.mem_map, Finset.mem_map]

private def listEmbedding (e : V ↪ W) : List V ↪ List W :=
  ⟨List.map e, List.map_injective_iff.mpr e.injective⟩

omit [DecidableEq V] [DecidableEq W] in
theorem list_map_preimage (e : V ↪ W) (l : List W)
    (h : ∀ x ∈ l, ∃ a : V, e a = x) : ∃ l' : List V, l'.map e = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨t', ht'⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    exact ⟨b :: t', by rw [List.map_cons, hb, ht']⟩

private theorem orders_map (e : V ↪ W) (S : Finset V) :
    orders (S.map e) = (orders S).map (listEmbedding e) := by
  ext l
  rw [mem_orders, Finset.mem_map]
  constructor
  · rintro ⟨hn, hS⟩
    obtain ⟨l', rfl⟩ := list_map_preimage e l (by
      intro x hx
      have h := List.mem_toFinset.mpr hx
      rw [hS] at h
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
      exact ⟨a, ha⟩)
    refine ⟨l', (mem_orders _ _).mpr ⟨(List.nodup_map_iff e.injective).mp hn, ?_⟩, rfl⟩
    rw [list_toFinset_map] at hS
    exact Finset.map_injective e hS
  · rintro ⟨l', hl', rfl⟩
    obtain ⟨hn, hS⟩ := (mem_orders _ _).mp hl'
    exact ⟨hn.map e.injective, (list_toFinset_map e l').trans (congrArg (Finset.map e) hS)⟩

private theorem orderWeight_map (e : V ↪ W) (D : Finset W → K) (l : List V) :
    orderWeight D (l.map e) = orderWeight (fun A => D (A.map e)) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hEq := list_toFinset_map e (a :: t)
    rw [List.map_cons] at hEq
    rw [List.map_cons, orderWeight, orderWeight, hEq, ih]

/-- Relabel a finite set of ordered gaps and all its prefix slacks together. -/
theorem rootOrderSum_map (e : V ↪ W) (D : Finset W → K) (S : Finset V) :
    rootOrderSum D (S.map e) = rootOrderSum (fun A => D (A.map e)) S := by
  unfold rootOrderSum
  rw [orders_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro l _
  change orderWeight D (l.map e).tail = _
  cases l with
  | nil => rfl
  | cons a t => exact orderWeight_map e D t

end Relabel

end MarkovScattering.WordResidue
