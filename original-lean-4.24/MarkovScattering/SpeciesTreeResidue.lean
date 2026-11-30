import MarkovScattering.SpeciesTreeCut
import Mathlib.Analysis.Complex.Basic

/-! Local tensor residues on the same ordinary interval channels as the
scalar planar region. The coefficient is the sum over the diagrams that
carry the selected channel. -/

namespace MarkovScattering.SpeciesTree

open WordPlanarTrees WordGeometry Matrix Filter Topology
noncomputable section

variable {m : ℕ} {A : Type*} [Fintype A]

def scaleChannel (d : LocalData m A) (J : Finset (Fin m)) (z : ℂ) : LocalData m A :=
  { d with propagator := fun I a b => if J = I then z * d.propagator I a b else d.propagator I a b }

private theorem branchChannel_subset {T : Tree m} {J : Finset (Fin m)} (hJ : J ∈ T.branchChannels) :
    J.Nonempty ∧ J ⊆ T.gaps := by
  induction T with
  | tip => simp [Tree.branchChannels] at hJ
  | node j L R ihL ihR =>
    rcases List.mem_cons.mp hJ with rfl | h
    · simp [Tree.gaps]
    · rcases List.mem_append.mp h with hL | hR
      · exact ⟨(ihL hL).1,(ihL hL).2.trans
          (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))⟩
      · exact ⟨(ihR hR).1,(ihR hR).2.trans
          (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))⟩

theorem ordered_branchChannels_nodup {T : Tree m} {S : Finset (Fin m)} (hT : OrderedOn T S) :
    T.branchChannels.Nodup := by
  induction T generalizing S with
  | tip => simp [Tree.branchChannels]
  | node j L R ihL ihR =>
    have hs := hT.gaps
    obtain ⟨hj,hL,hR⟩ := hT
    rw [Tree.branchChannels,List.nodup_cons,List.nodup_append]
    refine ⟨?_,ihL hL,ihR hR,?_⟩
    · rw [hs]
      intro h
      rcases List.mem_append.mp h with h | h
      · have hsub := (branchChannel_subset h).2
        rw [hL.gaps] at hsub
        exact (left_ssubset hj).ne (Finset.Subset.antisymm (left_ssubset hj).1 hsub)
      · have hsub := (branchChannel_subset h).2
        rw [hR.gaps] at hsub
        exact (right_ssubset hj).ne (Finset.Subset.antisymm (right_ssubset hj).1 hsub)
    · intro U hU V hV h
      subst V
      obtain ⟨⟨u,hu⟩,hUL⟩ := branchChannel_subset hU
      have hUR := (branchChannel_subset hV).2
      rw [hL.gaps] at hUL
      rw [hR.gaps] at hUR
      exact Finset.disjoint_left.mp (split_separated S j).1 (hUL hu) (hUR hu)

theorem ordered_channels_nodup {T : Tree m} {S : Finset (Fin m)} (hT : OrderedOn T S) :
    T.channels.Nodup :=
  (ordered_branchChannels_nodup hT).tail

/-- The number of occurrences of a channel records exactly the scaling of
each diagram, including when non-ordered shapes would repeat that channel. -/
theorem scaleChannel_currents (d : LocalData m A) (J : Finset (Fin m)) (z : ℂ)
    (T : Tree m) (i : ℕ) (a : A) :
    diagramCurrent (scaleChannel d J z) T i a = z ^ (T.channels.count J) * diagramCurrent d T i a ∧
      branchCurrent (scaleChannel d J z) T i a =
        z ^ (T.branchChannels.count J) * branchCurrent d T i a := by
  classical
  induction T generalizing i a with
  | tip => simp [diagramCurrent,branchCurrent_tip,scaleChannel,Tree.channels,Tree.branchChannels]
  | node j L R hL hR =>
    have hd (b : A) : diagramCurrent (scaleChannel d J z) (.node j L R) i b =
        z ^ ((WordPlanarTrees.Tree.node j L R).channels.count J) * diagramCurrent d (.node j L R) i b := by
      rw [diagramCurrent_node,diagramCurrent_node,Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro r _
      rw [(hL i l).2,(hR (i+L.tips) r).2]
      simp only [Tree.channels,Tree.branchChannels,List.tail_cons,List.count_append,pow_add]
      change d.vertex j L.gaps R.gaps b l r * _ * _ = _
      ring
    refine ⟨hd a,?_⟩
    rw [branchCurrent_node,branchCurrent_node,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [hd e]
    by_cases h : J = (WordPlanarTrees.Tree.node j L R).gaps
    · subst J
      simp only [scaleChannel,if_true,Tree.channels,Tree.branchChannels,List.tail_cons,
        List.count_cons_self,pow_succ]
      ring
    · have h' : (WordPlanarTrees.Tree.node j L R).gaps ≠ J := fun e => h e.symm
      simp only [scaleChannel,if_neg h,Tree.channels,Tree.branchChannels,List.tail_cons,
        List.count_cons_of_ne h']
      ring

def channelPart (d : LocalData m A) (S J : Finset (Fin m)) (i : ℕ) (a : A) : ℂ :=
  ∑ T ∈ (trees S).filter (fun T => J ∈ T.channels), diagramCurrent d T i a

def regularPart (d : LocalData m A) (S J : Finset (Fin m)) (i : ℕ) (a : A) : ℂ :=
  ∑ T ∈ (trees S).filter (fun T => J ∉ T.channels), diagramCurrent d T i a

/-- Scaling one propagator by z scales exactly the trees carrying the
channel. In the ordered planar sum that channel cannot occur twice. -/
theorem treeSum_scaleChannel (d : LocalData m A) (S J : Finset (Fin m))
    (z : ℂ) (i : ℕ) (a : A) :
    treeSum (scaleChannel d J z) S i a = z * channelPart d S J i a + regularPart d S J i a := by
  unfold treeSum channelPart regularPart
  rw [Finset.mul_sum,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  rw [(scaleChannel_currents d J z T i a).1,(ordered_channels_nodup ((mem_trees _ _).1 hT)).count]
  by_cases ht : J ∈ T.channels <;> simp [ht]

variable [DecidableEq A]

/-- The actual signed Markov reading has a simple pole when only the chosen
matrix propagator is divided by its channel coordinate. The residue is the
channel's own local-tensor contribution. -/
theorem observe_singleChannelPole (d : LocalData m A) (S J : Finset (Fin m))
    (z : ℂ) (hz : z ≠ 0) (i : ℕ) (a : A) :
    z * observe (scaleChannel d J z⁻¹) S i a =
      channelPart d S J i a + z * regularPart d S J i a := by
  rw [observe_eq_treeSum,treeSum_scaleChannel,mul_add,← mul_assoc,mul_inv_cancel₀ hz,one_mul]

/-- At fixed local data with the single declared pole, the normalized
Markov reading converges to the corresponding tensor cut coefficient. -/
theorem observe_singleChannelResidue (d : LocalData m A) (S J : Finset (Fin m))
    (i : ℕ) (a : A) :
    Tendsto (fun z : ℂ => z * observe (scaleChannel d J z⁻¹) S i a) (𝓝[≠] (0 : ℂ))
      (𝓝 (channelPart d S J i a)) := by
  have h : Continuous (fun z : ℂ => channelPart d S J i a + z * regularPart d S J i a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have ht : Tendsto (fun z : ℂ => channelPart d S J i a + z * regularPart d S J i a) (𝓝[≠] (0 : ℂ))
      (𝓝 (channelPart d S J i a)) := by
    have ht₀ := (h.continuousAt (x := (0 : ℂ))).tendsto
    have ht₁ := ht₀.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    simpa using ht₁
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (observe_singleChannelPole d S J z hz i a).symm

private theorem branchChannel_context {T : Tree m} {J : Finset (Fin m)} (hJ : J ∈ T.branchChannels) :
    ∃ (C : Context m) (j : Fin m) (L R : Tree m),
      (WordPlanarTrees.Tree.node j L R).gaps = J ∧ T = C.plug (.node j L R) := by
  induction T with
  | tip => simp [Tree.branchChannels] at hJ
  | node j L R ihL ihR =>
    rcases List.mem_cons.mp hJ with rfl | h
    · exact ⟨.hole,j,L,R,rfl,rfl⟩
    · rcases List.mem_append.mp h with hL | hR
      · obtain ⟨C,k,U,V,hk,hL⟩ := ihL hL
        exact ⟨.left j C R,k,U,V,hk,by rw [hL,Context.plug]⟩
      · obtain ⟨C,k,U,V,hk,hR⟩ := ihR hR
        exact ⟨.right j L C,k,U,V,hk,by rw [hR,Context.plug]⟩

/-- Every summand of the residue really cuts a proper internal line. Its
two remaining currents and the matrix numerator give the local factor. -/
theorem channelTerm_factorizes (d : LocalData m A) {T : Tree m} {J : Finset (Fin m)}
    (hJ : J ∈ T.channels) (i : ℕ) :
    ∃ (C : Context m) (H : Tree m), H.gaps = J ∧ T = C.plug H ∧ C ≠ .hole ∧
      diagramCurrent d T i =
        amputatedContext d C H i *ᵥ ((Matrix.of (d.propagator J)) *ᵥ diagramCurrent d H (C.offset i)) := by
  cases T with
  | tip => simp [Tree.channels,Tree.branchChannels] at hJ
  | node j L R =>
    change J ∈ L.branchChannels ++ R.branchChannels at hJ
    rcases List.mem_append.mp hJ with hL | hR
    · obtain ⟨C,k,U,V,hk,hL⟩ := branchChannel_context hL
      let P := Context.left j C R
      refine ⟨P,.node k U V,hk,by rw [hL]; rfl,by simp [P],?_⟩
      rw [hL,← hk]
      exact diagramCurrent_internalCut d P (by simp [P]) k U V i
    · obtain ⟨C,k,U,V,hk,hR⟩ := branchChannel_context hR
      let P := Context.right j L C
      refine ⟨P,.node k U V,hk,by rw [hR]; rfl,by simp [P],?_⟩
      rw [hR,← hk]
      exact diagramCurrent_internalCut d P (by simp [P]) k U V i

end
end MarkovScattering.SpeciesTree
