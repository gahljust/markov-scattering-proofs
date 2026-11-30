import MarkovScattering.GraphRecursion
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

open scoped BigOperators

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V] [Field K]

private def decidableComponentAt (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (u : {v // v ∈ S}) : Finset V :=
  (S.attach.filter fun v => (G.induce (↑S : Set V)).Reachable u v).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- The finite reachability computation on the vertices in `S`. -/
def decidableComponents (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Finset V) :=
  S.attach.image (decidableComponentAt G S)

theorem decidableComponents_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    decidableComponents G S = components G S := by
  unfold decidableComponents components
  congr 1
  funext u
  change (S.attach.filter fun v => (G.induce (↑S : Set V)).Reachable u v).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
    (@Finset.filter _ (fun v => (G.induce (↑S : Set V)).Reachable u v)
      (Classical.decPred _) S.attach).map ⟨Subtype.val, Subtype.val_injective⟩
  congr 1
  ext v
  simp only [Finset.mem_filter]

private theorem block_ssubset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a : {v // v ∈ S}) (B : Finset V) (hB : B ∈ decidableComponents G (S.erase a.val)) :
    B ⊂ S := by
  rw [decidableComponents_eq] at hB
  exact Finset.ssubset_of_subset_of_ssubset (component_subset hB) (Finset.erase_ssubset a.property)

/-- Evaluate the full-prefix sum by deleting vertices and recursing on the residual
components. This computes reachability on a finite subtype and never enumerates orders. -/
def deletionEval (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V → K) (S : Finset V) : K :=
  if S.Nonempty then
    (∑ a ∈ S.attach, ∏ B ∈ (decidableComponents G (S.erase a.val)).attach,
      deletionEval G D B.val) / D S
  else 1
termination_by S.card
decreasing_by exact Finset.card_lt_card (block_ssubset G S a B.val B.property)

theorem deletionEval_eq_orderSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V → K) (S : Finset V) (hadd : AdditiveOn G D S) (hnz : NonzeroOn D S) :
    deletionEval G D S = orderSum D S := by
  by_cases hS : S.Nonempty
  · rw [deletionEval, if_pos hS, orderSum_graphDeletion G D S hS hadd hnz]
    congr 1
    rw [← Finset.sum_attach S (fun a => ∏ B ∈ components G (S.erase a), orderSum D B)]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.prod_attach (components G (S.erase a.val)) (orderSum D)]
    have he : decidableComponents G (S.erase a.val) = components G (S.erase a.val) :=
      decidableComponents_eq G _
    rw [← he]
    apply Finset.prod_congr rfl
    intro B _
    have hB := block_ssubset G S a B.val B.property
    exact deletionEval_eq_orderSum G D B.val (hadd.mono hB.1) (hnz.mono hB.1)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [deletionEval]
    simp
termination_by S.card
decreasing_by exact Finset.card_lt_card hB

/-- Evaluate the proper-prefix sum, skipping the full-set denominator. -/
def rootDeletionEval (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V → K) (S : Finset V) : K :=
  if S.Nonempty then
    ∑ a ∈ S, ∏ B ∈ decidableComponents G (S.erase a), deletionEval G D B
  else 1

theorem rootDeletionEval_eq_rootOrderSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V → K) (S : Finset V) (hadd : AdditiveOn G D S)
    (hnz : ∀ ⦃T : Finset V⦄, T ⊂ S → T.Nonempty → D T ≠ 0) :
    rootDeletionEval G D S = rootOrderSum D S := by
  by_cases hS : S.Nonempty
  · rw [rootDeletionEval, if_pos hS, rootOrderSum_graphDeletion G D S hS hadd hnz]
    apply Finset.sum_congr rfl
    intro a ha
    rw [decidableComponents_eq]
    apply Finset.prod_congr rfl
    intro B hB
    have hBS : B ⊂ S :=
      Finset.ssubset_of_subset_of_ssubset (component_subset hB) (Finset.erase_ssubset ha)
    exact deletionEval_eq_orderSum G D B (hadd.mono hBS.1)
      (fun _ hT => hnz (Finset.ssubset_of_subset_of_ssubset hT hBS))
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [rootDeletionEval, rootOrderSum, orders, List.permutations_nil, orderWeight]

end MarkovScattering
