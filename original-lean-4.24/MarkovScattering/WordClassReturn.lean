import MarkovScattering.WordContraction
import MarkovScattering.WordClosedClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace MarkovScattering.WordResidue

open WordChain WordGeometry WordPlanarTrees FiniteReturn

variable {m : ℕ}

theorem card_outside_add_card (J : Finset (Fin m)) : (outside J).card + J.card = m := by
  simpa [outside] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)

theorem outside_card_pos {J : Finset (Fin m)} (hJ : J ≠ Finset.univ) :
    0 < (outside J).card :=
  Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr
    ((Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hJ⟩ : J ⊂ Finset.univ).2))

/-- Attach a contracted word after the blocked prefix, interpreting its letters
as the original surviving gaps. -/
noncomputable def attachWord {J : Finset (Fin m)} (u : State m) (hu : letters u = J)
    (v : State (outside J).card) : State m :=
  ⟨v.val.map (survivingGap J) ++ u.val, by
    rw [List.nodup_append']
    refine ⟨v.property.1.map (survivingGap J).injective, u.property.1, ?_⟩
    intro a ha h₁
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    have hMem : survivingGap J b ∈ letters u := List.mem_toFinset.mpr h₁
    exact survivingGap_notMem J b
      (Eq.mp (congrArg (fun S => survivingGap J b ∈ S) hu) hMem), by
    have hCard := card_outside_add_card J
    have huLen : u.val.length = J.card := (card_letters u).symm.trans (congrArg Finset.card hu)
    rw [List.length_append, List.length_map, huLen]
    have h := v.property.2
    omega⟩

theorem attachWord_mem {J : Finset (Fin m)} (u : State m) (hu : letters u = J)
    (v : State (outside J).card) : attachWord u hu v ∈ descendants u :=
  mem_descendants.mpr ⟨v.val.map (survivingGap J), rfl⟩

theorem attachWord_injective {J : Finset (Fin m)} (u : State m) (hu : letters u = J) :
    Function.Injective (attachWord u hu) := by
  intro v w h
  have he := congrArg Subtype.val h
  change v.val.map (survivingGap J) ++ u.val = w.val.map (survivingGap J) ++ u.val at he
  exact Subtype.ext ((List.map_injective_iff.mpr (survivingGap J).injective)
    (List.append_inj_left' he rfl))

theorem attachWord_surjective {J : Finset (Fin m)} (u : State m) (hu : letters u = J)
    (w : State m) (hw : w ∈ descendants u) : ∃ v, attachWord u hu v = w := by
  obtain ⟨t, he⟩ := mem_descendants.mp hw
  have hN := w.property.1
  rw [← he, List.nodup_append'] at hN
  obtain ⟨v, hv⟩ := list_map_preimage (survivingGap J).toEmbedding t (by
    intro a ha
    have hNot : a ∉ J := by
      intro hm
      have hu' : a ∈ letters u := hu.symm ▸ hm
      exact hN.2.2 ha (List.mem_toFinset.mp hu')
    have hOut : a ∈ outside J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩
    have ha' : a ∈ Finset.univ.map (survivingGap J).toEmbedding := by
      rw [survivingGap_map_univ]
      exact hOut
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ha'
    exact ⟨i, hi⟩)
  change v.map (survivingGap J) = t at hv
  have hn : v.Nodup := (List.nodup_map_iff (survivingGap J).injective).mp
    (show (v.map (survivingGap J)).Nodup by rw [hv]; exact hN.1)
  have hLen : v.length < (outside J).card := by
    have hW := w.property.2
    have hCard := card_outside_add_card J
    have huLen : u.val.length = J.card := (card_letters u).symm.trans (congrArg Finset.card hu)
    rw [← he, ← hv, List.length_append, List.length_map, huLen] at hW
    omega
  exact ⟨⟨v, hn, hLen⟩, Subtype.ext (by
    change v.map (survivingGap J) ++ u.val = w.val
    rw [show v.map (survivingGap J) = t from hv, he])⟩

@[simp] theorem attachWord_root {J : Finset (Fin m)} (u : State m) (hu : letters u = J)
    (hk : 0 < (outside J).card) : attachWord u hu (root hk) = u := Subtype.ext rfl

theorem attachWord_leaf_iff {J : Finset (Fin m)} (u : State m) (hu : letters u = J)
    (v : State (outside J).card) : leaf (attachWord u hu v) ↔ leaf v := by
  have hCard := card_outside_add_card J
  have hLen : u.val.length = J.card := by rw [← card_letters, hu]
  change (v.val.map (survivingGap J) ++ u.val).length = m - 1 ↔
    v.val.length = (outside J).card - 1
  rw [List.length_append, List.length_map, hLen]
  have hV := v.property.2
  omega

theorem letters_attachWord {J : Finset (Fin m)} (u : State m) (hu : letters u = J)
    (v : State (outside J).card) :
    letters (attachWord u hu v) = (letters v).map (survivingGap J).toEmbedding ∪ J := by
  change (v.val.map (survivingGap J).toEmbedding ++ u.val).toFinset = _
  rw [List.toFinset_append, list_toFinset_map (survivingGap J).toEmbedding v.val]
  exact congrArg ((letters v).map (survivingGap J).toEmbedding ∪ ·) hu

private theorem attachWord_child {J : Finset (Fin m)} (u : State m) (hu : letters u = J)
    (v w : State (outside J).card) : Child (attachWord u hu v) (attachWord u hu w) ↔ Child v w := by
  cases hw : w.val with
  | nil =>
    constructor
    · intro h
      have hLen := child_length h
      change (w.val.map (survivingGap J) ++ u.val).length =
        (v.val.map (survivingGap J) ++ u.val).length + 1 at hLen
      simp only [List.length_append, List.length_map, hw, List.length_nil] at hLen
      omega
    · intro h
      exact (h.1 hw).elim
  | cons a t =>
    constructor
    · intro h
      refine ⟨by rw [hw]; exact List.cons_ne_nil _ _, ?_⟩
      apply Subtype.ext
      have he := congrArg Subtype.val h.2
      change (w.val.map (survivingGap J) ++ u.val).tail =
        v.val.map (survivingGap J) ++ u.val at he
      simp only [hw, List.map_cons, List.cons_append, List.tail_cons] at he
      change w.val.tail = v.val
      rw [hw, List.tail_cons]
      exact (List.map_injective_iff.mpr (survivingGap J).injective)
        (List.append_inj_left' he rfl)
    · intro h
      have he := congrArg Subtype.val h.2
      change w.val.tail = v.val at he
      simp only [hw, List.tail_cons] at he
      refine ⟨by change w.val.map (survivingGap J) ++ u.val ≠ []
                 rw [hw]
                 exact List.cons_ne_nil _ _,
        Subtype.ext ?_⟩
      change (w.val.map (survivingGap J) ++ u.val).tail =
        v.val.map (survivingGap J) ++ u.val
      simp [hw, he]

/-- The actual transition probabilities on a closed descendant class, expressed
using its surviving-gap words. -/
noncomputable def classKernel (D : Finset (Fin m) → ℝ) (C : ℝ)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J)
    (v w : State (outside J).card) : ℝ :=
  kernel D C (attachWord u hu v) (attachWord u hu w)

/-- The class rows keep their whole mass when the channel erasure vanishes. -/
theorem classKernel_sum (D : Finset (Fin m) → ℝ) (C : ℝ)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hZero : D J = 0)
    (hQ : ∀ v w, 0 ≤ kernel D C v w) (v : State (outside J).card) :
    ∑ w, classKernel D C u hu v w = 1 := by
  unfold classKernel
  calc
    _ = ∑ w ∈ descendants u, kernel D C (attachWord u hu v) w := by
      exact Finset.sum_bij (fun w _ => attachWord u hu w) (fun w _ => attachWord_mem _ _ _)
        (fun _ _ _ _ h => attachWord_injective _ _ h)
        (fun w hw => by
          obtain ⟨x, hx⟩ := attachWord_surjective u hu w hw
          exact ⟨x, Finset.mem_univ _, hx⟩) (fun _ _ => rfl)
    _ = ∑ w, kernel D C (attachWord u hu v) w := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      apply le_antisymm _ (hQ _ _)
      exact le_of_not_gt fun hPos => hw (mem_descendants.mpr
        (descendants_closed D C u (hu.symm ▸ hZero) hPos
          (mem_descendants.mp (attachWord_mem u hu v))))
    _ = 1 := kernel_sum _ _ _

/-- Relabelling the class preserves all append-to-erase ratios. The only clock
change is the common ratio of remaining gaps to original gaps. -/
noncomputable def classRate (J : Finset (Fin m)) : ℝ :=
  ((outside J).card : ℝ) / (m : ℝ)

private theorem classRate_pos {J : Finset (Fin m)} (hJ : J ≠ Finset.univ) :
    0 < classRate J := by
  have hk := outside_card_pos hJ
  have hm : 0 < m := by have := card_outside_add_card J; omega
  exact div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hm)

private theorem classRate_le_one (J : Finset (Fin m)) (hJ : J ≠ Finset.univ) :
    classRate J ≤ 1 := by
  have hk := outside_card_pos hJ
  have hcard := card_outside_add_card J
  have hm : 0 < m := by omega
  exact (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr (by omega))

private theorem appendRate_class (J : Finset (Fin m)) (hJ : J ≠ Finset.univ) :
    (appendRate m : ℝ) = classRate J * appendRate (outside J).card := by
  have hk : 0 < ((outside J).card : ℝ) := Nat.cast_pos.mpr (outside_card_pos hJ)
  simp only [classRate, appendRate, div_eq_mul_inv, one_mul]
  calc _ = (((outside J).card : ℝ) * ((outside J).card : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
         rw [mul_inv_cancel₀ hk.ne', one_mul]
       _ = _ := by ac_rfl

private theorem classKernel_off_diag (D : Finset (Fin m) → ℝ) (C : ℝ)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (v w : State (outside J).card) (hne : v ≠ w) :
    classKernel D C u hu v w = classRate J * kernel (contractedDatum D J) C v w := by
  unfold classKernel
  have he : attachWord u hu v ≠ attachWord u hu w :=
    fun h => hne (attachWord_injective u hu h)
  have hr := appendRate_class J hJ
  by_cases hAppend : Child v w
  · rw [kernel_append _ _ ((attachWord_child u hu v w).mpr hAppend),
      kernel_append _ _ hAppend, hr]
  · by_cases hErase : Child w v
    · rw [kernel_erase _ _ ((attachWord_child u hu w v).mpr hErase),
        kernel_erase _ _ hErase, eraseRate_eq, eraseRate_eq, letters_attachWord, hr]
      unfold contractedDatum contractedSlack
      ac_rfl
    · rw [kernel_off_edge D C he (fun h => hAppend ((attachWord_child u hu v w).mp h))
        (fun h => hErase ((attachWord_child u hu w v).mp h)),
        kernel_off_edge _ _ hne hAppend hErase, mul_zero]

/-- The class kernel is a lazy version of the contracted kernel. The diagonal
accounts for exactly the time lost to proposals of gaps already in the prefix. -/
theorem classKernel_eq (D : Finset (Fin m) → ℝ) (C : ℝ)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (hZero : D J = 0) (hQ : ∀ v w, 0 ≤ kernel D C v w) (v w : State (outside J).card) :
    classKernel D C u hu v w = classRate J * kernel (contractedDatum D J) C v w +
      (if v = w then 1 - classRate J else 0) := by
  by_cases he : v = w
  · subst w
    let E : Finset (State (outside J).card) := Finset.univ.erase v
    have hBig :
        (∑ w ∈ E, classKernel D C u hu v w) + classKernel D C u hu v v = 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ v), classKernel_sum D C u hu hZero hQ]
    have hSmall :
        (∑ w ∈ E, kernel (contractedDatum D J) C v w) +
          kernel (contractedDatum D J) C v v = 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ v), kernel_sum]
    have hOff :
        (∑ w ∈ E, classKernel D C u hu v w) =
          ∑ w ∈ E, classRate J * kernel (contractedDatum D J) C v w := by
      apply Finset.sum_congr rfl
      intro w hw
      exact classKernel_off_diag D C u hu hJ v w (Ne.symm (Finset.mem_erase.mp hw).1)
    rw [← Finset.mul_sum] at hOff
    rw [hOff] at hBig
    simp only [ite_true]
    calc
      _ = 1 - classRate J * ∑ w ∈ E, kernel (contractedDatum D J) C v w := by linarith only [hBig]
      _ = _ := by
        have hs : (∑ w ∈ E, kernel (contractedDatum D J) C v w) =
            1 - kernel (contractedDatum D J) C v v := by linarith only [hSmall]
        rw [hs]
        ring
  · rw [classKernel_off_diag D C u hu hJ v w he, if_neg he, add_zero]

/-- Strictly positive proper outside subsets inherit the original strictly
positive slacks away from the blocked channel. -/
theorem contracted_positiveSlacks (D : Finset (Fin m) → ℝ) (C : ℝ) (hC : 0 < C)
    (J : Finset (Fin m))
    (hStrict : ∀ S, S.Nonempty → S ≠ Finset.univ → S ≠ J → 0 < D S) :
    PositiveSlacks (contractedDatum D J) C := by
  refine ⟨hC, ?_⟩
  intro A hn hp
  obtain ⟨hU, hUp, hUJ⟩ := contracted_union_proper hn
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hp⟩)
  exact hStrict _ hU hUp.ne hUJ

/-- A rooted chain obtained by restricting the original word kernel to one
closed descendant class and relabelling its states by surviving-gap words. -/
noncomputable def classModel (D : Finset (Fin m) → ℝ) (C : ℝ) (hC : 0 < C)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (hZero : D J = 0) (hQ : ∀ v w, 0 ≤ kernel D C v w)
    (hStrict : ∀ S, S.Nonempty → S ≠ Finset.univ → S ≠ J → 0 < D S) :
    RootedChain (State (outside J).card) where
  P := classKernel D C u hu
  mass := WordChain.mass (contractedDatum D J) C
  root := WordChain.root (outside_card_pos hJ)
  nonneg v w := hQ (attachWord u hu v) (attachWord u hu w)
  rowSum := classKernel_sum D C u hu hZero hQ
  positive := mass_pos _ _ (contracted_positiveSlacks D C hC J hStrict)
  stationary w := by
    let d := contractedDatum D J
    have hSta := mass_stationary d C hC.ne' (fun A ha hProper =>
      ((contracted_positiveSlacks D C hC J hStrict).2 A ha hProper).ne') w
    change ∑ v, WordChain.mass d C v * classKernel D C u hu v w = WordChain.mass d C w
    simp_rw [classKernel_eq D C u hu hJ hZero hQ, mul_add, mul_left_comm _ (classRate J)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSta]
    have hDiag : (∑ v, WordChain.mass d C v * (if v = w then 1 - classRate J else 0)) =
        WordChain.mass d C w * (1 - classRate J) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
    rw [hDiag]
    ring
  toRoot v := by
    refine Relation.ReflTransGen.mono ?_
      (reaches_root _ _ (contracted_positiveSlacks D C hC J hStrict) (outside_card_pos hJ) v)
    intro x y hP
    change 0 < classKernel D C u hu x y
    rw [classKernel_eq D C u hu hJ hZero hQ]
    apply add_pos_of_pos_of_nonneg (mul_pos (classRate_pos hJ) hP)
    split_ifs
    · exact sub_nonneg.mpr (classRate_le_one J hJ)
    · exact le_rfl

/-- Count observed steps to first return in the class, observing only its blocked
prefix and the original maximal descendants. The relabelling sends this window
to the empty word and the maximal surviving-gap words. -/
noncomputable def classTraceReturn (D : Finset (Fin m) → ℝ) (C : ℝ) (hC : 0 < C)
    {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (hZero : D J = 0) (hQ : ∀ v w, 0 ≤ kernel D C v w)
    (hStrict : ∀ S, S.Nonempty → S ≠ Finset.univ → S ≠ J → 0 < D S) : ℝ :=
  let M := classModel D C hC u hu hJ hZero hQ hStrict
  let hk := outside_card_pos hJ
  expectedFirstReturn (M.traceKernel (window hk)) ⟨root hk, root_mem_window hk⟩

/-- The return time on a closed class computes the contracted planar amplitude
in the same unit as the original word kernel. -/
theorem classTraceReturn_eq_contracted_amplitude (D : Finset (Fin m) → ℝ) (C : ℝ)
    (hC : 0 < C) {J : Finset (Fin m)} (u : State m) (hu : letters u = J) (hJ : J ≠ Finset.univ)
    (hI : Interval J) (hZero : D J = 0) (hQ : ∀ v w, 0 ≤ kernel D C v w)
    (hStrict : ∀ S, S.Nonempty → S ≠ Finset.univ → S ≠ J → 0 < D S)
    (hAdd : AdditiveOn (lineGraph m) D Finset.univ) (hK : 2 ≤ (outside J).card) :
    classTraceReturn D C hC u hu hJ hZero hQ hStrict =
      1 + C ^ ((outside J).card - 1) * amplitude (contractedDatum D J) Finset.univ := by
  let hk := outside_card_pos hJ
  have h := (classModel D C hC u hu hJ hZero hQ hStrict).trace_expectedFirstReturn
    (window hk) (root_mem_window hk)
  have hOrders : classTraceReturn D C hC u hu hJ hZero hQ hStrict =
      1 + C ^ ((outside J).card - 1) * rootOrderSum (contractedDatum D J) Finset.univ := by
    simpa only [classTraceReturn, classModel, mass_root, div_one, sum_window_mass _ _ hk hK] using h
  rw [hOrders, rootOrderSum_eq_amplitude _ _ (interval_univ _)
    (contractedDatum_additive D J hI hZero hAdd)]
  intro S hp hn
  exact ((contracted_positiveSlacks D C hC J hStrict).2 S hn hp.ne).ne'

end MarkovScattering.WordResidue
