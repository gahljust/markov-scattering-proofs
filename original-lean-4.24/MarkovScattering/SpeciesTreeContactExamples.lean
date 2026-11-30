import MarkovScattering.SpeciesTreeContactMarkov

/-! Genuine contacts are exact finite tensor contractions, independent of
propagator choices. The first quartic scalar coefficient is a concrete check. -/

namespace MarkovScattering.SpeciesTree.Contact
noncomputable section

variable {p : ℕ} {L J A : Type*} [Fintype A] [DecidableEq A]

def corolla (k : Fin p) (j : J) (prep : Fin (k.val+2) → L) : Shape p L J :=
  .node k j (fun i => .leaf (prep i))

theorem current_corolla (d : LocalData p L J A) (k : Fin p) (j : J)
    (prep : Fin (k.val+2) → L) (a : A) :
    current d (corolla k j prep) a =
      ∑ q : Fin (k.val+2) → A, d.vertex k j (fun i => [prep i]) a q *
        ∏ i, d.external (prep i) (q i) := by
  simp only [corolla,current,Shape.word,connection,ite_mul,one_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro q _
  simp

/-- Fix a scalar cubic/quartic alphabet and turn off its cubic tensor.
The remaining rooted three-child vertex is a scalar quartic contact. -/
def quarticScalar {L : Type*} (g : ℂ) (P : List L → ℂ)
    (external : L → ℂ) : LocalData 2 L Unit Unit where
  external := fun l _ => external l
  vertex := fun k _ _ _ _ => if k.val = 1 then g else 0
  propagator := fun w _ _ => P w

def three {L : Type*} (l r s : L) : Fin 3 → L := ![l,r,s]

theorem quartic_contact (g : ℂ) (P : List L → ℂ) (external : L → ℂ) (l r s : L) :
    current (quarticScalar g P external) (corolla (1 : Fin 2) () (three l r s)) () =
      g * (external l * external r * external s) := by
  rw [current_corolla]
  simp [quarticScalar,Fin.prod_univ_succ,three,mul_assoc]

private theorem leaf_of_leafCount_one (T : Shape p L J) (h : T.leafCount = 1) :
    ∃ l, T = .leaf l := by
  cases T with
  | leaf l => exact ⟨l,rfl⟩
  | node k j c =>
    have hl : (∑ _ : Fin (k.val+2), (1 : ℕ)) ≤ ∑ i, (c i).leafCount :=
      Finset.sum_le_sum (fun i _ => (c i).leafCount_pos)
    change (∑ i, (c i).leafCount) = 1 at h
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hl
    omega

private theorem leafChildren_of_minimal (k : Fin p) (c : Fin (k.val+2) → Shape p L J)
    (h : (∑ i, (c i).leafCount) = k.val+2) :
    ∃ l : Fin (k.val+2) → L, c = fun i => .leaf (l i) := by
  classical
  have h' (i : Fin (k.val+2)) : (c i).leafCount = 1 := by
    have hp : 1 ≤ (c i).leafCount := (c i).leafCount_pos
    have hless : (∑ j ∈ (Finset.univ : Finset (Fin (k.val+2))).erase i, (1 : ℕ)) ≤
        ∑ j ∈ Finset.univ.erase i, (c j).leafCount :=
      Finset.sum_le_sum (fun j _ => (c j).leafCount_pos)
    have hre : (∑ j ∈ (Finset.univ : Finset (Fin (k.val+2))).erase i, (c j).leafCount) +
        (c i).leafCount = k.val+2 := (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans h
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] at hless
    omega
  choose l hl using fun i => leaf_of_leafCount_one (c i) (h' i)
  exact ⟨l,funext hl⟩

@[simp] theorem corolla_word (k : Fin p) (j : J) (prep : Fin (k.val+2) → L) :
    (corolla k j prep).word = List.ofFn prep := by
  simp only [corolla,Shape.word]
  have he : ∀ (n : ℕ) (f : Fin n → L), (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      simp only [List.ofFn_succ,List.flatten_cons,List.singleton_append,ih]
  exact he _ _

/-- The first rooted multiplicity of a fixed valence observes just its
contact. At that size every competing shape has zero root tensor. -/
theorem observe_eq_first_contact {L J : Type*} [Fintype L] [Fintype J] [Unique J]
    (d : LocalData p L J A) (k : Fin p) (prep : Fin (k.val+2) → L)
    (hd : ∀ a : Fin p, a ≠ k → ∀ j w x q, d.vertex a j w x q = 0) (a : A) :
    observe d (List.ofFn prep) a = current d (corolla k default prep) a := by
  classical
  let T := corolla k (default : J) prep
  have hT : T ∈ trees (List.ofFn prep) := (mem_trees _ _).2 (corolla_word _ _ _)
  rw [observe_eq_treeSum,treeSum]
  refine Finset.sum_eq_single T (fun U hU hne => ?_) (fun hn => (hn hT).elim)
  have hw := (mem_trees _ _).1 hU
  have hn : U.leafCount = k.val+2 := by
    rw [U.leafCount_eq_word_length,hw,List.length_ofFn]
  cases U with
  | leaf l =>
    change 1 = k.val+2 at hn
    omega
  | node ar j c =>
    by_cases har : ar = k
    · subst ar
      change (∑ i, (c i).leafCount) = k.val+2 at hn
      obtain ⟨ls,rfl⟩ := leafChildren_of_minimal k c hn
      have hj : j = default := Subsingleton.elim _ _
      subst j
      have he : List.ofFn ls = List.ofFn prep := (corolla_word k default ls).symm.trans hw
      have hls : ls = prep := List.ofFn_injective he
      exact (hne (congrArg (corolla k default) hls)).elim
    · simp [current,hd ar har]

theorem quartic_observe {L : Type*} [Fintype L] (g : ℂ) (P : List L → ℂ)
    (external : L → ℂ) (l r s : L) :
    observe (quarticScalar g P external) [l,r,s] () =
      g * (external l * external r * external s) := by
  have hword : List.ofFn (three l r s) = [l,r,s] := by simp [three,List.ofFn_succ]
  rw [← hword,observe_eq_first_contact _ (1 : Fin 2)]
  · exact quartic_contact g P external l r s
  · intro a h j w b q
    have h' : a.val ≠ 1 := fun hh => h (Fin.ext hh)
    simp [quarticScalar,h']

end
end MarkovScattering.SpeciesTree.Contact
