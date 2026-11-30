import MarkovScattering.WordCanonicalUniqueness
import MarkovScattering.WordResidueLimit
import MarkovScattering.WordFacets

/-! # The degree bound and uniqueness for word amplitudes along an affine line -/

namespace MarkovScattering.WordCanonicalUniqueness

open Polynomial WordGeometry WordPlanarTrees Filter
open scoped Topology BigOperators

noncomputable section

variable {m : ℕ}

/-- The proper nonempty interval channels, equivalently the facets for
positive interval data. -/
def facets (m : ℕ) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun I => I.Nonempty ∧ I ≠ Finset.univ ∧ Interval I

theorem mem_facets (I : Finset (Fin m)) :
    I ∈ facets m ↔ I.Nonempty ∧ I ≠ Finset.univ ∧ Interval I := by
  classical
  simp [facets]

theorem facets_nonempty (hm : 2 ≤ m) : (facets m).Nonempty := by
  let i : Fin m := ⟨0, by omega⟩
  refine ⟨{i}, (mem_facets _).mpr ⟨by simp, ?_, ?_⟩⟩
  · intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  · intro a ha b hb x hax hxb
    simp only [Finset.mem_singleton] at ha hb ⊢
    subst a
    subst b
    exact le_antisymm hxb hax

private theorem branch_mem_subset (T : Tree m) {I : Finset (Fin m)}
    (h : I ∈ T.branchChannels) : I.Nonempty ∧ I ⊆ T.gaps := by
  induction T with
  | tip => simp [Tree.branchChannels] at h
  | node a L R ihL ihR =>
    change I ∈ (WordPlanarTrees.Tree.node a L R).gaps :: (L.branchChannels ++ R.branchChannels) at h
    rcases List.mem_cons.mp h with he | he
    · subst I
      exact ⟨⟨a, by simp [Tree.gaps]⟩, Finset.Subset.refl _⟩
    · rcases List.mem_append.mp he with hL | hR
      · exact ⟨(ihL hL).1, (ihL hL).2.trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
      · exact ⟨(ihR hR).1, (ihR hR).2.trans
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩

private theorem branch_nodup {T : Tree m} {S : Finset (Fin m)} (h : OrderedOn T S) :
    T.branchChannels.Nodup := by
  induction T generalizing S with
  | tip => simp [Tree.branchChannels]
  | node a L R ihL ihR =>
    obtain ⟨ha, hL, hR⟩ := h
    rw [Tree.branchChannels, List.nodup_cons, List.nodup_append']
    refine ⟨?_, ihL hL, ihR hR, ?_⟩
    · intro H
      have hnode : (WordPlanarTrees.Tree.node a L R).gaps = S := OrderedOn.gaps ⟨ha, hL, hR⟩
      rw [hnode] at H
      rcases List.mem_append.mp H with H | H
      · exact (left_ssubset ha).ne (Finset.Subset.antisymm (left_ssubset ha).1
          (hL.gaps ▸ (branch_mem_subset L H).2))
      · exact (right_ssubset ha).ne (Finset.Subset.antisymm (right_ssubset ha).1
          (hR.gaps ▸ (branch_mem_subset R H).2))
    · intro I hIL hIR
      obtain ⟨⟨x, hx⟩, hsubL⟩ := branch_mem_subset L hIL
      have hsubR := (branch_mem_subset R hIR).2
      rw [hL.gaps] at hsubL
      rw [hR.gaps] at hsubR
      exact Finset.disjoint_left.mp (split_separated S a).1 (hsubL hx) (hsubR hx)

theorem channels_nodup {T : Tree m} {S : Finset (Fin m)} (h : OrderedOn T S) :
    T.channels.Nodup :=
  (branch_nodup h).sublist (List.tail_sublist _)

def linePoint (y v : Fin m → ℝ) (t : ℝ) : Fin m → ℝ := fun i => y i + t * v i

def slope (v : Fin m → ℝ) (I : Finset (Fin m)) : ℝ := ∑ i ∈ I, v i

def root (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ) (I : Finset (Fin m)) : ℝ :=
  -(slack c y I) / slope v I

/-- The restricted slack is exactly the affine pole factor at its intersection. -/
theorem eval_factor_eq_slack (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (I : Finset (Fin m)) (h : slope v I ≠ 0) (t : ℝ) :
    (factor (slope v) (root c y v) I).eval t = slack c (linePoint y v t) I := by
  rw [eval_factor]
  unfold root
  have hslack : slack c (linePoint y v t) I = slack c y I + t * slope v I := by
    unfold slack linePoint slope
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hslack]
  field_simp [h]
  ring

theorem linePoint_mem_slice (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (hy : y ∈ slice c) (hv : ∑ i, v i = 0) (t : ℝ) : linePoint y v t ∈ slice c := by
  change ∑ i, y i = scale c at hy
  change ∑ i, linePoint y v t i = scale c
  unfold linePoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hy, hv, mul_zero, add_zero]

theorem tree_channels_subset {T : Tree m} (hT : T ∈ trees Finset.univ) :
    T.channels.toFinset ⊆ facets m := by
  intro I hI
  obtain ⟨hn, hc, hp⟩ := ((mem_trees _ _).mp hT).channels_intervals (interval_univ m)
    (List.mem_toFinset.mp hI)
  exact (mem_facets I).mpr ⟨hn, hp.ne, hc⟩

/-- The common numerator of the actual planar tree sum on the chosen line. -/
def treeNumerator (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ) : Polynomial ℝ :=
  ∑ T ∈ trees (Finset.univ : Finset (Fin m)),
    denominator (facets m \ T.channels.toFinset) (slope v) (root c y v)

theorem treeNumerator_degree (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ) :
    (treeNumerator c y v).natDegree ≤ (facets m).card - (m - 1) := by
  unfold treeNumerator
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro T hT
  have hordered := (mem_trees _ _).mp hT
  have hcard : T.channels.toFinset.card = m - 1 := by
    rw [List.toFinset_card_of_nodup (channels_nodup hordered), Tree.channels_length,
      hordered.junctions]
    simp
  rw [← hcard, ← Finset.card_sdiff_of_subset (tree_channels_subset hT)]
  unfold denominator
  apply (Polynomial.natDegree_prod_le _ _).trans
  have H (I : Finset (Fin m)) : (factor (slope v) (root c y v) I).natDegree ≤ 1 := by
    unfold factor
    exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_sub_C])
  calc
    _ ≤ ∑ _ ∈ facets m \ T.channels.toFinset, 1 := Finset.sum_le_sum fun I _ => H I
    _ = _ := by simp

/-- Clearing the facet denominator gives the actual planar tree sum, with one
simple factor for every allowed facet and no polynomial ambiguity. -/
theorem treeNumerator_candidate_eq (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (hs : ∀ I ∈ facets m, slope v I ≠ 0) {t : ℝ}
    (ht : ∀ I ∈ facets m, t ≠ root c y v I) :
    candidate (facets m) (slope v) (root c y v) (treeNumerator c y v) t =
      amplitude (slack c (linePoint y v t)) Finset.univ := by
  unfold candidate treeNumerator amplitude
  rw [Polynomial.eval_finset_sum, div_eq_mul_inv, Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro T hT
  have hsub := tree_channels_subset hT
  have hordered := (mem_trees _ _).mp hT
  have hsplit : denominator (facets m) (slope v) (root c y v) =
      denominator (facets m \ T.channels.toFinset) (slope v) (root c y v) *
        denominator T.channels.toFinset (slope v) (root c y v) :=
    (Finset.prod_sdiff hsub).symm
  have hdiff : (denominator (facets m \ T.channels.toFinset) (slope v) (root c y v)).eval t ≠ 0 :=
    eval_denominator_ne (fun I hI => hs I (Finset.mem_sdiff.mp hI).1)
      (fun I hI => ht I (Finset.mem_sdiff.mp hI).1)
  rw [hsplit, eval_mul, div_mul_cancel_left₀ hdiff _, diagramWeight_eq_prod,
    ← List.prod_toFinset _ (channels_nodup hordered), Finset.prod_inv_distrib]
  congr 1
  simp only [denominator, eval_prod]
  exact Finset.prod_congr rfl fun I hI => eval_factor_eq_slack c y v I (hs I (hsub hI)) t

/-- On each transverse affine line the actual planar amplitude is the
unique strict-degree candidate with its simple-facet residues. -/
theorem unique_tree_candidate (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (hs : ∀ I ∈ facets m, slope v I ≠ 0) (hr : Set.InjOn (root c y v) (facets m))
    (p : Polynomial ℝ) (hp : p.natDegree < (facets m).card)
    (hres : ∀ I ∈ facets m, residue (facets m) (slope v) (root c y v) p I =
      residue (facets m) (slope v) (root c y v) (treeNumerator c y v) I) :
    p = treeNumerator c y v := by
  apply numerator_eq_of_residues hs hr hp _ hres
  have hdeg := treeNumerator_degree c y v
  have hpos := Finset.card_pos.mpr (facets_nonempty hm)
  omega

end
end MarkovScattering.WordCanonicalUniqueness
