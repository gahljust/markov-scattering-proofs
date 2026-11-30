import MarkovScattering.WordFacetWitness

open scoped BigOperators

namespace MarkovScattering.WordChain

variable {m : ℕ}

/-- A descendant has the ancestor as its chronological prefix, which is a suffix
of the reversed list representation. -/
noncomputable def descendants (w : State m) : Finset (State m) := by
  classical
  exact Finset.univ.filter fun v => w.val <:+ v.val

@[simp] theorem mem_descendants {w v : State m} :
    v ∈ descendants w ↔ w.val <:+ v.val := by
  classical
  simp [descendants]

theorem self_mem_descendants (w : State m) : w ∈ descendants w :=
  mem_descendants.mpr List.suffix_rfl

theorem descendants_injective : Function.Injective (@descendants m) := by
  intro w v he
  have h₁ : w.val <:+ v.val := mem_descendants.mp (he.symm ▸ self_mem_descendants v)
  have h₂ : v.val <:+ w.val := mem_descendants.mp (he ▸ self_mem_descendants w)
  exact Subtype.ext (h₁.eq_of_length_le h₂.length_le)

private theorem descendants_letters_ssubset {w v : State m}
    (h : w.val <:+ v.val) (hne : v ≠ w) : letters w ⊂ letters v := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro a ha
    exact List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp ha))
  · intro he
    have hc := congrArg Finset.card he
    rw [card_letters, card_letters] at hc
    exact hne (Subtype.ext (h.eq_of_length hc).symm)

/-- The words at which erasure is blocked by the designated channel. -/
noncomputable def blockers (J : Finset (Fin m)) : Finset (State m) :=
  Finset.univ.filter fun w => letters w = J

@[simp] theorem mem_blockers {J : Finset (Fin m)} {w : State m} :
    w ∈ blockers J ↔ letters w = J := by simp [blockers]

theorem card_blockers (J : Finset (Fin m)) (hJ : J ≠ Finset.univ) :
    (blockers J).card = J.card.factorial := by
  have hCard : J.card < m := by
    have h := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hJ⟩)
    simpa using h
  have hBij : (blockers J).card = (orders J).card := by
    refine Finset.card_bij (fun w _ => w.val) (fun w hw => (mem_orders _ _).mpr
      ⟨w.property.1, mem_blockers.mp hw⟩) (fun _ _ _ _ h => Subtype.ext h) ?_
    intro l hl
    obtain ⟨hn, he⟩ := (mem_orders _ _).mp hl
    have hc : l.length = J.card := by rw [← he, List.card_toFinset, hn.dedup]
    exact ⟨⟨l, hn, hc ▸ hCard⟩, mem_blockers.mpr he, rfl⟩
  rw [hBij, orders, List.card_toFinset,
    (List.nodup_permutations _ J.nodup_toList).dedup, List.length_permutations, Finset.length_toList]

/-- The descendant classes rooted at a word with exactly the designated letter set. -/
noncomputable def facetClasses (J : Finset (Fin m)) : Finset (Finset (State m)) :=
  (blockers J).image descendants

theorem card_facetClasses (J : Finset (Fin m)) (hJ : J ≠ Finset.univ) :
    (facetClasses J).card = J.card.factorial := by
  rw [facetClasses, Finset.card_image_of_injective _ descendants_injective, card_blockers J hJ]

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive reachability in the word kernel. -/
abbrev Reach (D : Finset (Fin m) → K) (C : K) :=
  Relation.ReflTransGen (fun w v => 0 < kernel D C w v)

/-- A nonempty class whose states communicate and have no positive edge out. -/
def ClosedClass (D : Finset (Fin m) → K) (C : K) (A : Finset (State m)) : Prop :=
  A.Nonempty ∧ (∀ ⦃w v⦄, w ∈ A → v ∈ A → Reach D C w v) ∧
    (∀ ⦃w v⦄, w ∈ A → 0 < kernel D C w v → v ∈ A)

private theorem reaches_descendant (D : Finset (Fin m) → K) (C : K)
    (hm : 0 < m) {w v : State m} (h : w.val <:+ v.val) : Reach D C w v := by
  obtain ⟨s, hs⟩ := h
  induction s generalizing v with
  | nil =>
    have hEq : w = v := Subtype.ext hs
    rw [hEq]
  | cons a s ih =>
    have hv : v.val ≠ [] := by rw [← hs]; exact List.cons_ne_nil _ _
    have hp : s ++ w.val = (parent v).val := by
      change s ++ w.val = v.val.tail
      rw [← hs]
      rfl
    apply (ih hp).tail
    rw [kernel_append D C (parent_child v hv)]
    exact div_pos zero_lt_one (Nat.cast_pos.mpr hm)

private theorem descendant_reaches_ancestor (D : Finset (Fin m) → K) (C : K)
    (hC : 0 < C) (hm : 0 < m) {w v : State m} (h : w.val <:+ v.val)
    (hP : ∀ x : State m, w.val <:+ x.val → x ≠ w → 0 < D (letters x)) :
    Reach D C v w := by
  obtain ⟨s, hs⟩ := h
  induction s generalizing v with
  | nil =>
    have hEq : w = v := Subtype.ext hs
    rw [hEq]
  | cons a s ih =>
    have hv : v.val ≠ [] := by rw [← hs]; exact List.cons_ne_nil _ _
    have hp : s ++ w.val = (parent v).val := by
      change s ++ w.val = v.val.tail
      rw [← hs]
      rfl
    have hNe : v ≠ w := by
      intro he
      have hLen := congrArg List.length hs
      rw [he, List.length_append, List.length_cons] at hLen
      omega
    apply (ih hp).head
    rw [kernel_erase D C (parent_child v hv)]
    exact div_pos (hP v ⟨a :: s, hs⟩ hNe) (mul_pos (Nat.cast_pos.mpr hm) hC)

omit [IsStrictOrderedRing K] in
private theorem class_closed_path (D : Finset (Fin m) → K) (C : K)
    {A : Finset (State m)}
    (hClosed : ∀ ⦃w v⦄, w ∈ A → 0 < kernel D C w v → v ∈ A)
    {w v : State m} (hw : w ∈ A) (hReach : Reach D C w v) : v ∈ A := by
  induction hReach with
  | refl => exact hw
  | tail _ hxy ih => exact hClosed ih hxy

private theorem reaches_blocker (D : Finset (Fin m) → K) (C : K) (hC : 0 < C)
    (hm : 0 < m) (J : Finset (Fin m)) (hJ : J ≠ Finset.univ)
    (hStrict : ∀ S, S.Nonempty → S ≠ Finset.univ → S ≠ J → 0 < D S)
    (w : State m) : ∃ u ∈ blockers J, Reach D C w u := by
  by_cases he : letters w = J
  · exact ⟨w, mem_blockers.mpr he, .refl⟩
  · by_cases hw : w.val = []
    · obtain ⟨u, hu⟩ := exists_letters J hJ
      refine ⟨u, mem_blockers.mpr hu, ?_⟩
      rw [show w = root hm from Subtype.ext hw]
      exact root_reaches D C hm u
    · obtain ⟨u, hu, hr⟩ := reaches_blocker D C hC hm J hJ hStrict (parent w)
      refine ⟨u, hu, hr.head ?_⟩
      rw [kernel_erase D C (parent_child w hw)]
      exact div_pos (hStrict _ (letters_nonempty hw) (letters_ne_univ w) he)
        (mul_pos (Nat.cast_pos.mpr hm) hC)
termination_by w.val.length
decreasing_by
  have := child_length (parent_child w hw)
  omega

private theorem descendants_closedClass (D : Finset (Fin m) → K) (C : K)
    (hC : 0 < C) (hm : 0 < m) {J : Finset (Fin m)} (hZero : D J = 0)
    (hStrict : ∀ S, S.Nonempty → S ≠ Finset.univ → S ≠ J → 0 < D S)
    {w : State m} (hw : w ∈ blockers J) :
    ClosedClass D C (descendants w) := by
  have he := mem_blockers.mp hw
  refine ⟨⟨w, self_mem_descendants _⟩, ?_, ?_⟩
  · intro u v hu hv
    have hP (x : State m) (hDesc : w.val <:+ x.val) (hNe : x ≠ w) :
        0 < D (letters x) := by
      have hs := descendants_letters_ssubset hDesc hNe
      have hn : (letters x).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_lt_card hs
        omega
      exact hStrict _ hn (letters_ne_univ x) (fun h => hs.ne (he.trans h.symm))
    exact (descendant_reaches_ancestor D C hC hm (mem_descendants.mp hu) hP).trans
      (reaches_descendant D C hm (mem_descendants.mp hv))
  · intro u v hu hv
    exact mem_descendants.mpr
      (descendants_closed D C w (he.symm ▸ hZero) hv (mem_descendants.mp hu))

/-- At a single channel zero the closed communicating classes are exactly the
descendant subtrees of the words whose letter set is that channel. -/
theorem closedClass_iff_mem_facetClasses (D : Finset (Fin m) → K) (C : K)
    (hC : 0 < C) (hm : 0 < m) (J : Finset (Fin m)) (hJ : J ≠ Finset.univ)
    (hZero : D J = 0) (hStrict : ∀ S, S.Nonempty → S ≠ Finset.univ → S ≠ J → 0 < D S)
    (A : Finset (State m)) :
    ClosedClass D C A ↔ A ∈ facetClasses J := by
  constructor
  · rintro ⟨⟨w, hw⟩, hComm, hClosed⟩
    obtain ⟨u, hu, hReach⟩ := reaches_blocker D C hC hm J hJ hStrict w
    have huA := class_closed_path D C hClosed hw hReach
    have hDesc := descendants_closedClass D C hC hm hZero hStrict hu
    apply Finset.mem_image.mpr
    refine ⟨u, hu, Finset.Subset.antisymm ?_ ?_⟩
    · intro v hv
      exact class_closed_path D C hClosed huA (hDesc.2.1 (self_mem_descendants u) hv)
    · intro v hv
      exact class_closed_path D C hDesc.2.2 (self_mem_descendants u) (hComm huA hv)
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    exact descendants_closedClass D C hC hm hZero hStrict hw

/-- For the kinematic kernel, a single vanishing interval gives exactly the
classes indexed by its distinct ordered prefixes. -/
theorem single_facet_closedClass_iff (c : Finset (Fin m) → K) (y : Fin m → K)
    (hm : 2 ≤ m) (hc : ∀ I ∈ WordGeometry.intervalTerms Finset.univ, 0 < c I)
    (J : Finset (Fin m)) (hJ : J ≠ Finset.univ) (hR : WordGeometry.InRegion c y)
    (hZero : WordGeometry.slack c y J = 0)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → WordGeometry.Interval I → I ≠ J →
      0 < WordGeometry.slack c y I) (A : Finset (State m)) :
    ClosedClass (WordGeometry.slack c y) (WordGeometry.scale c) A ↔ A ∈ facetClasses J :=
  closedClass_iff_mem_facetClasses _ _ (WordGeometry.scale_pos c hm hc) (by omega) J hJ hZero
    (WordGeometry.other_subset_pos_of_single_facet c y J hR hRest) A

end Ordered

end MarkovScattering.WordChain
