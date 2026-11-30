import MarkovScattering.WordPlanarTrees
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

open scoped BigOperators

namespace MarkovScattering.WordPlanarTrees

open WordGeometry

variable {m : ℕ}

private theorem trees_card_split (S : Finset (Fin m)) (hS : S.Nonempty) :
    (trees S).card = ∑ a ∈ S, (trees (left S a)).card * (trees (right S a)).card := by
  rw [trees, if_pos hS, Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_product]
    exact Finset.sum_attach S (fun a => (trees (left S a)).card * (trees (right S a)).card)
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro T hA hB
    obtain ⟨⟨L, R⟩, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨⟨L', R'⟩, _, he⟩ := Finset.mem_map.mp hB
    change Tree.node b.val L' R' = Tree.node a.val L R at he
    exact hab (Subtype.ext (Tree.node.inj he).1.symm)

private theorem left_card_rank (S : Finset (Fin m)) (i : Fin S.card) :
    (left S (S.orderEmbOfFin rfl i)).card = i.val := by
  let e := S.orderEmbOfFin rfl
  have h : left S (e i) = (Finset.Iio i).map e.toEmbedding := by
    ext a
    simp only [left, Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨ha, hai⟩
      obtain ⟨j, hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨a, ha⟩
      have hj' : e j = a := congrArg Subtype.val hj
      have hlt : e j < e i := hj' ▸ hai
      exact ⟨j, e.lt_iff_lt.mp hlt, hj'⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨S.orderEmbOfFin_mem rfl j, e.strictMono hj⟩
  change (left S (e i)).card = i.val
  rw [h, Finset.card_map, Fin.card_Iio]

private theorem right_card_rank (S : Finset (Fin m)) (i : Fin S.card) :
    (right S (S.orderEmbOfFin rfl i)).card = S.card - 1 - i.val := by
  have hi := S.orderEmbOfFin_mem rfl i
  have hEr := Finset.card_erase_add_one hi
  rw [erase_eq_split, Finset.card_union_of_disjoint (split_separated S _).1, left_card_rank] at hEr
  omega

private theorem catalan_sum_rank (S : Finset (Fin m)) :
    (∑ a ∈ S, catalan (left S a).card * catalan (right S a).card) =
      ∑ i : Fin S.card, catalan i.val * catalan (S.card - 1 - i.val) := by
  symm
  refine Finset.sum_bij (fun i _ => S.orderEmbOfFin rfl i) (fun i _ => S.orderEmbOfFin_mem rfl i)
    (fun _ _ _ _ he => (S.orderEmbOfFin rfl).injective he) ?_ ?_
  · intro a ha
    obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨a, ha⟩
    exact ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  · intro i _
    rw [left_card_rank, right_card_rank]

private theorem catalan_sum_card (n : ℕ) (hn : 0 < n) :
    (∑ i : Fin n, catalan i.val * catalan (n - 1 - i.val)) = catalan n := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ k => simp only [Nat.succ_sub_one, catalan_succ]

/-- There are Catalan-many independently enumerated ordered full binary trees
on every finite set of gap labels. -/
theorem trees_card_catalan (S : Finset (Fin m)) : (trees S).card = catalan S.card := by
  by_cases hS : S.Nonempty
  · rw [trees_card_split S hS]
    calc
      _ = ∑ a ∈ S, catalan (left S a).card * catalan (right S a).card := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [trees_card_catalan (left S a), trees_card_catalan (right S a)]
      _ = _ := by
        rw [catalan_sum_rank, catalan_sum_card _ (Finset.card_pos.mpr hS)]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [catalan_zero]
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card (left_ssubset ha)
  · exact Finset.card_lt_card (right_ssubset ha)

theorem univ_trees_card_catalan (m : ℕ) :
    (trees (Finset.univ : Finset (Fin m))).card = catalan m := by
  simpa using trees_card_catalan (Finset.univ : Finset (Fin m))

end MarkovScattering.WordPlanarTrees
