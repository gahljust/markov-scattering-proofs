import MarkovScattering.PlanarTrace
import Mathlib.Order.Interval.Finset.Fin

/-! The kinematic dictionary. Two ordered gap endpoints `i ≤ j` specify the
pair of external legs `(i, j+1)`. An interval slack is the square of the total
momentum of its consecutive legs for a symmetric bilinear form and null legs. -/

namespace MarkovScattering.Kinematics

open WordGeometry

noncomputable section

variable {m : ℕ}

private def strictPairs {ι : Type*} [LinearOrder ι] (S : Finset ι) : Finset (ι × ι) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2)

private def weakPairs {ι : Type*} [LinearOrder ι] (S : Finset ι) : Finset (ι × ι) :=
  (S ×ˢ S).filter (fun p => p.1 ≤ p.2)

private def segment (p : Fin m × Fin m) := Finset.Icc p.1 p.2

private def channelEntry (s : Fin (m+1) → Fin (m+1) → ℝ) (p : Fin m × Fin m) : ℝ :=
  s p.1.castSucc p.2.succ

/-- Adjacent Mandelstam entries. -/
def adjacent (s : Fin (m+1) → Fin (m+1) → ℝ) (i : Fin m) : ℝ := s i.castSucc i.succ

/-- Negative nonadjacent Mandelstam entries, indexed by the gap interval.
The interval determines its two endpoints uniquely. -/
def fixed (s : Fin (m+1) → Fin (m+1) → ℝ) (I : Finset (Fin m)) : ℝ :=
  -∑ p ∈ (strictPairs (Finset.univ : Finset (Fin m))).filter (fun p => segment p = I), channelEntry s p

private theorem interval_Icc (a b : Fin m) : Interval (Finset.Icc a b) := by
  intro _ hx _ hy _ hlu hur
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1.trans hlu, hur.trans (Finset.mem_Icc.mp hy).2⟩

private theorem span_mem (S : Finset (Fin m)) (hi : Interval S) {a b : Fin m} (hab : a < b) :
    Finset.Icc a b ∈ intervalTerms S ↔ a ∈ S ∧ b ∈ S := by
  have ha : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩
  have hb : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩
  rw [mem_intervalTerms]
  refine ⟨fun h => ⟨h.1 ha, h.1 hb⟩, ?_⟩
  rintro ⟨hx, hy⟩
  exact ⟨fun z hz => hi _ hx _ hy z (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2,
    Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab.ne⟩, interval_Icc a b⟩

private theorem slack_eq_gapPairs (s : Fin (m+1) → Fin (m+1) → ℝ) (S : Finset (Fin m)) (hi : Interval S) :
    slack (fixed s) (adjacent s) S = ∑ p ∈ weakPairs S, channelEntry s p := by
  have filtered : (strictPairs (Finset.univ : Finset (Fin m))).filter
      (fun p => segment p ∈ intervalTerms S) = strictPairs S := by
    ext p
    simp only [strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, segment]
    by_cases h : p.1 < p.2 <;> simp [h, span_mem S hi, and_comm]
  have decomp : weakPairs S = S.diag ∪ strictPairs S := by
    ext ⟨i,j⟩
    simp only [weakPairs, strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_diag]
    constructor
    · rintro ⟨⟨hi,hj⟩, hij⟩
      exact (lt_or_eq_of_le hij).elim (fun h => Or.inr ⟨⟨hi,hj⟩,h⟩) (fun h => Or.inl ⟨hi,h⟩)
    · rintro (⟨hi,rfl⟩ | ⟨hs,hlt⟩)
      · exact ⟨⟨hi,hi⟩,le_rfl⟩
      · exact ⟨hs,hlt.le⟩
  have dis : Disjoint S.diag (strictPairs S) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    exact (Finset.mem_filter.mp hs).2.ne (Finset.mem_diag.mp hp).2
  simp only [slack, fixed, Finset.sum_neg_distrib, sub_neg_eq_add,
    Finset.sum_fiberwise_eq_sum_filter, filtered, decomp, Finset.sum_union dis, Finset.sum_diag]
  rfl

private theorem gapPairs_eq_legPairs (s : Fin (m+1) → Fin (m+1) → ℝ) (a b : Fin m) :
    (∑ p ∈ weakPairs (Finset.Icc a b), channelEntry s p) =
      ∑ p ∈ strictPairs (Finset.Icc a.castSucc b.succ), s p.1 p.2 := by
  apply Finset.sum_bij (fun p _ => (p.1.castSucc, p.2.succ))
  · rintro ⟨i,j⟩ hp
    simp only [weakPairs, strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Fin.le_iff_val_le_val, Fin.lt_iff_val_lt_val, Fin.coe_castSucc, Fin.val_succ] at hp ⊢
    omega
  · rintro ⟨i,j⟩ _ ⟨u,v⟩ _ he
    exact Prod.ext (Fin.castSucc_injective m (congrArg Prod.fst he)) (Fin.succ_injective m (congrArg Prod.snd he))
  · rintro ⟨i,j⟩ hp
    simp only [strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Fin.le_iff_val_le_val, Fin.lt_iff_val_lt_val, Fin.coe_castSucc, Fin.val_succ] at hp
    let u : Fin m := ⟨i.val, by omega⟩
    let v : Fin m := ⟨j.val - 1, by omega⟩
    refine ⟨(u,v), ?_, Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
    · simp only [weakPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Fin.le_iff_val_le_val, u, v]
      omega
    · change j.val - 1 + 1 = j.val
      omega
  · intro _ _
    rfl

/-- The affine slack is the planar Mandelstam sum of all pairs in the consecutive block. -/
theorem slack_eq_channel_pairs (s : Fin (m+1) → Fin (m+1) → ℝ) (a b : Fin m) :
    slack (fixed s) (adjacent s) (Finset.Icc a b) =
      ∑ p ∈ strictPairs (Finset.Icc a.castSucc b.succ), s p.1 p.2 := by
  rw [slack_eq_gapPairs s _ (interval_Icc a b), gapPairs_eq_legPairs]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pair invariants of null momenta in a real vector space with a symmetric bilinear form. -/
def mandelstam (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : Fin (m+1) → E) (i j : Fin (m+1)) : ℝ :=
  2 * B (p i) (p j)

private theorem square_sum (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : Fin (m+1) → E)
    (hsym : ∀ x y, B x y = B y x) (hnull : ∀ i, B (p i) (p i) = 0) (L : Finset (Fin (m+1))) :
    B (∑ i ∈ L, p i) (∑ i ∈ L, p i) = ∑ z ∈ strictPairs L, mandelstam B p z.1 z.2 := by
  let f (i j : Fin (m+1)) := if i < j then B (p i) (p j) else 0
  have entry (i j) : B (p i) (p j) = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.asymm]
    · subst j; simp [f, hnull]
    · simp [f, h, h.asymm, hsym (p i) (p j)]
  calc
    _ = ∑ i ∈ L, ∑ j ∈ L, B (p i) (p j) := by
      simp only [map_sum, LinearMap.sum_apply]
      exact Finset.sum_comm
    _ = (∑ i ∈ L, ∑ j ∈ L, f i j) + ∑ i ∈ L, ∑ j ∈ L, f j i := by
      conv_lhs => enter [2,i,2,j]; rw [entry]
      simp_rw [Finset.sum_add_distrib]
    _ = 2 * ∑ i ∈ L, ∑ j ∈ L, f i j := by
      rw [Finset.sum_comm (f := fun i j => f j i)]
      ring
    _ = _ := by
      simp only [strictPairs, Finset.sum_filter, Finset.sum_product, mandelstam, Finset.mul_sum, f]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp

/-- Every interval denominator is exactly the squared momentum through its channel. -/
theorem slack_eq_momentum_square (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : Fin (m+1) → E)
    (hsym : ∀ x y, B x y = B y x) (hnull : ∀ i, B (p i) (p i) = 0) (a b : Fin m) :
    slack (fixed (mandelstam B p)) (adjacent (mandelstam B p)) (Finset.Icc a b) =
      B (∑ i ∈ Finset.Icc a.castSucc b.succ, p i) (∑ i ∈ Finset.Icc a.castSucc b.succ, p i) := by
  rw [slack_eq_channel_pairs, square_sum B p hsym hnull]

/-- The propagator denominator read directly from the supplied momenta. Only
nonempty consecutive channels occur in the planar trees. -/
def routedSquare (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : Fin (m+1) → E) (I : Finset (Fin m)) : ℝ :=
  if h : I.Nonempty then
    let q := ∑ i ∈ Finset.Icc (I.min' h).castSucc (I.max' h).succ, p i
    B q q
  else 0

theorem slack_eq_routedSquare (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : Fin (m+1) → E)
    (hsym : ∀ x y, B x y = B y x) (hnull : ∀ i, B (p i) (p i) = 0)
    (I : Finset (Fin m)) (hn : I.Nonempty) (hi : Interval I) :
    slack (fixed (mandelstam B p)) (adjacent (mandelstam B p)) I = routedSquare B p I := by
  have span : Finset.Icc (I.min' hn) (I.max' hn) = I := by
    ext z
    exact ⟨fun hz => hi _ (I.min'_mem hn) _ (I.max'_mem hn) _ (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2,
      fun hz => Finset.mem_Icc.mpr ⟨I.min'_le _ hz, I.le_max' _ hz⟩⟩
  simpa only [routedSquare, dif_pos hn, span] using
    slack_eq_momentum_square B p hsym hnull (I.min' hn) (I.max' hn)

/-- Conservation and the null final (root) leg imply the affine slice constraint. -/
theorem conservation_slice (hm : 0 < m) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : Fin (m+1) → E) (pRoot : E)
    (hsym : ∀ x y, B x y = B y x) (hnull : ∀ i, B (p i) (p i) = 0)
    (hr : B pRoot pRoot = 0) (hc : (∑ i, p i) + pRoot = 0) :
    (∑ i, adjacent (mandelstam B p) i) = scale (fixed (mandelstam B p)) := by
  let a : Fin m := ⟨0, hm⟩
  let b : Fin m := ⟨m-1, by omega⟩
  have hg : Finset.Icc a b = Finset.univ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val, a, b]
    omega
  have hl : Finset.Icc a.castSucc b.succ = Finset.univ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val,
      Fin.coe_castSucc, Fin.val_succ, a, b]
    omega
  have h := slack_eq_momentum_square B p hsym hnull a b
  rw [hg, hl, eq_neg_of_add_eq_zero_left hc] at h
  simp only [map_neg, LinearMap.neg_apply, neg_neg, hr] at h
  exact sub_eq_zero.mp h

/-- A measured return built directly from external momenta, on the positive
kinematic branch specified by the interval inequalities. The bilinear form is
an explicit input; no spacetime signature is inferred from the chain. -/
def momentumReturn (hm : 2 ≤ m) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : Fin (m+1) → E) (pRoot : E)
    (hsym : ∀ x y, B x y = B y x) (hnull : ∀ i, B (p i) (p i) = 0)
    (hr : B pRoot pRoot = 0) (hc : (∑ i, p i) + pRoot = 0)
    (hfix : ∀ I ∈ intervalTerms Finset.univ, 0 < fixed (mandelstam B p) I)
    (hi : InInterior (fixed (mandelstam B p)) (adjacent (mandelstam B p))) : ℝ :=
  planarReturn hm _ _ hfix (conservation_slice (by omega) B p pRoot hsym hnull hr hc) hi

theorem momentum_trace_return (hm : 2 ≤ m) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : Fin (m+1) → E) (pRoot : E)
    (hsym : ∀ x y, B x y = B y x) (hnull : ∀ i, B (p i) (p i) = 0)
    (hr : B pRoot pRoot = 0) (hc : (∑ i, p i) + pRoot = 0)
    (hfix : ∀ I ∈ intervalTerms Finset.univ, 0 < fixed (mandelstam B p) I)
    (hi : InInterior (fixed (mandelstam B p)) (adjacent (mandelstam B p))) :
    momentumReturn hm B p pRoot hsym hnull hr hc hfix hi =
      1 + scale (fixed (mandelstam B p)) ^ (m-1) * WordPlanarTrees.amplitude (routedSquare B p) Finset.univ := by
  rw [momentumReturn, planar_trace_return_eq_tree_amplitude]
  congr 2
  apply Finset.sum_congr rfl
  intro T hT
  simp only [WordPlanarTrees.diagramWeight_eq_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro I hI
  have h := ((WordPlanarTrees.mem_trees T _).mp hT).channels_intervals (interval_univ m) hI
  rw [slack_eq_routedSquare B p hsym hnull I h.1 h.2.1]

end
end MarkovScattering.Kinematics
