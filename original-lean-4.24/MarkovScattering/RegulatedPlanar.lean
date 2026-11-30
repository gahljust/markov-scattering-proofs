import MarkovScattering.IntervalKinematics
import MarkovScattering.FourPhase
import Mathlib.Analysis.Complex.Basic

/-! A fixed single-gap deletion rule measures the regulated planar scalar
tree amplitude at real kinematics, including points outside the positive slice.
The endpoint has four phases; the transitions are genuine probabilities. -/

namespace MarkovScattering.RegulatedPlanar
open WordGeometry WordPlanarTrees

noncomputable section
variable {m : ℕ}

/-- The first gap in each consecutive run. -/
def starts (S : Finset (Fin m)) := S.filter (fun a => ∀ b ∈ S, b.val+1 ≠ a.val)

theorem starts_nonempty {S : Finset (Fin m)} (h : S.Nonempty) : (starts S).Nonempty := by
  refine ⟨S.min' h, Finset.mem_filter.mpr ⟨S.min'_mem h, ?_⟩⟩
  intro b hb
  have hm : (S.min' h).val ≤ b.val := S.min'_le b hb
  omega

theorem starts_interval {S : Finset (Fin m)} (h : S.Nonempty) (hi : Interval S) :
    starts S = {S.min' h} := by
  ext a
  rw [Finset.mem_singleton]
  constructor
  · intro ha
    obtain ⟨ha,hp⟩ := Finset.mem_filter.mp ha
    apply le_antisymm _ (S.min'_le a ha)
    by_contra! hlt
    let b : Fin m := ⟨a.val-1, by have := a.isLt; omega⟩
    have low : (S.min' h).val < a.val := hlt
    have hi₁ : S.min' h ≤ b := by change (S.min' h).val ≤ a.val-1; omega
    have hi₂ : b ≤ a := by change a.val-1 ≤ a.val; omega
    exact hp b (hi _ (S.min'_mem h) _ ha _ hi₁ hi₂) (by change a.val-1+1=a.val; omega)
  · rintro rfl
    exact Finset.mem_filter.mpr ⟨S.min'_mem h, fun b hb => by
      have hb' : (S.min' h).val ≤ b.val := S.min'_le b hb
      omega⟩

private theorem start_in_union {A B : Finset (Fin m)} (hsep : Separated (lineGraph m) A B)
    {a : Fin m} (ha : a ∈ A) : a ∈ starts (A ∪ B) ↔ a ∈ starts A := by
  simp only [starts, Finset.mem_filter, Finset.mem_union, ha, true_or, true_and]
  constructor
  · intro h b hb
    exact h b (Or.inl hb)
  · intro h b hb he
    rcases hb with hb | hb
    · exact h b hb he
    · exact hsep.2 _ ha _ hb (Or.inr he)

theorem starts_separated {A B : Finset (Fin m)} (h : Separated (lineGraph m) A B) :
    starts (A ∪ B) = starts A ∪ starts B := by
  have hs : Separated (lineGraph m) B A :=
    ⟨h.1.symm,fun b hb a ha e => h.2 a ha b hb e.symm⟩
  ext a
  rw [Finset.mem_union]
  by_cases ha : a ∈ A
  · have hb : a ∉ starts B := fun h' => Finset.disjoint_left.mp h.1 ha (Finset.mem_filter.mp h').1
    simp [start_in_union h ha,hb]
  · have hA : a ∉ starts A := fun h' => ha (Finset.mem_filter.mp h').1
    by_cases hb : a ∈ B
    · rw [Finset.union_comm A, start_in_union hs hb]
      simp [hA]
    · simp [starts,ha,hb]

def shifted (D : Finset (Fin m) → ℝ) (ε : ℝ) (S : Finset (Fin m)) : ℂ :=
  (D S : ℂ) + (ε : ℂ) * (↑(starts S).card : ℂ) * Complex.I

theorem shifted_additive (D : Finset (Fin m) → ℝ) (ε : ℝ)
    (hD : AdditiveOn (lineGraph m) D Finset.univ) : AdditiveOn (lineGraph m) (shifted D ε) Finset.univ := by
  intro A B hAB hsep
  have dis : Disjoint (starts A) (starts B) :=
    hsep.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [shifted, hD hAB hsep, starts_separated hsep, Finset.card_union_of_disjoint dis,
    Nat.cast_add, Complex.ofReal_add]
  ring

theorem shifted_ne_zero (D : Finset (Fin m) → ℝ) {ε : ℝ} (he : 0 < ε)
    {S : Finset (Fin m)} (hs : S.Nonempty) : shifted D ε S ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [shifted] at hi
  exact hi.elim he.ne' (starts_nonempty hs).ne_empty

theorem shifted_channel (D : Finset (Fin m) → ℝ) (ε : ℝ) (S : Finset (Fin m))
    (hs : S.Nonempty) (hi : Interval S) : shifted D ε S = (D S : ℂ) + (ε : ℂ) * Complex.I := by
  simp [shifted,starts_interval hs hi]

/-- Each step erases one gap. Its only input is the current set's denominator.
The full set and the empty endpoint have no propagator. -/
def deletion (D : Finset (Fin m) → ℂ) (S T : Finset (Fin m)) : ℂ :=
  ∑ a ∈ S, if S.erase a = T then (if S = Finset.univ then 1 else (D S)⁻¹) else 0

private theorem deletion_act (D : Finset (Fin m) → ℂ) (f : Finset (Fin m) → ℂ) (S : Finset (Fin m)) :
    FourPhase.act (deletion D) f S =
    (if S = Finset.univ then 1 else (D S)⁻¹) * ∑ a ∈ S, f (S.erase a) := by
  simp only [FourPhase.act, deletion, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, Finset.mul_sum]

def terminal (S : Finset (Fin m)) : ℂ := if S = ∅ then 1 else 0

private theorem deletion_proper (D : Finset (Fin m) → ℂ) (S : Finset (Fin m)) (hp : S ≠ Finset.univ) :
    FourPhase.applyWord terminal (List.replicate S.card (deletion D)) S = orderSum D S := by
  by_cases hs : S.Nonempty
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hs)
    rw [hk, List.replicate_succ, FourPhase.applyWord, deletion_act, if_neg hp, orderSum_delete D S hs,
      div_eq_mul_inv, mul_comm ((D S)⁻¹)]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hcard : (S.erase a).card = k := by rw [Finset.card_erase_of_mem ha,hk]; rfl
    rw [← hcard, deletion_proper D (S.erase a) (fun he => hp (Finset.eq_univ_of_forall
      (fun x => Finset.erase_subset _ _ (he ▸ Finset.mem_univ x))))]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [FourPhase.applyWord, terminal]
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.erase_ssubset ha)

theorem deletion_root (hm : 0 < m) (D : Finset (Fin m) → ℂ) :
    FourPhase.applyWord terminal (List.replicate m (deletion D)) Finset.univ = rootOrderSum D Finset.univ := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hw : List.replicate m (deletion D) = List.replicate (k+1) (deletion D) :=
    congrArg (fun n => List.replicate n (deletion D)) hk
  rw [hw, List.replicate_succ]
  rw [FourPhase.applyWord, deletion_act, if_pos rfl, one_mul, rootOrderSum_delete D _ hs]
  apply Finset.sum_congr rfl
  intro a ha
  have hcard : (Finset.univ.erase a).card = k := by simp [hk]
  rw [← hcard, deletion_proper D _ (Finset.erase_ssubset ha).ne]

/-- Calibrate the endpoint reading by the known normalization of each Markov step. -/
def measured (D : Finset (Fin m) → ℝ) (ε : ℝ) : ℂ :=
  let A := deletion (shifted D ε)
  (FourPhase.scale A : ℂ)^m *
    FourPhase.observeWord (FourPhase.lift terminal) (List.replicate m A) (Finset.univ,0)

/-- Every cubic diagram gets the usual `D(I) + i ε` propagator on its internal channels.
There is no positivity assumption on the supplied real invariants. -/
theorem regulated_trace (hm : 0 < m) (D : Finset (Fin m) → ℝ) {ε : ℝ} (he : 0 < ε)
    (hD : AdditiveOn (lineGraph m) D Finset.univ) :
    measured D ε = amplitude (fun I => (D I : ℂ) + (ε : ℂ) * Complex.I) Finset.univ := by
  unfold measured
  simp only [FourPhase.observe_word, List.map_replicate, List.prod_replicate, deletion_root hm]
  have hn : (↑(FourPhase.scale (deletion (shifted D ε))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (FourPhase.scale_pos _).ne'
  simp only [FourPhase.phase, Matrix.cons_val_zero, one_mul, mul_div_cancel₀ _ (pow_ne_zero m hn)]
  rw [rootOrderSum_eq_amplitude _ _ (interval_univ m) (shifted_additive D ε hD)
    (fun _ _ hs => shifted_ne_zero D he hs)]
  apply Finset.sum_congr rfl
  intro T hT
  simp only [diagramWeight_eq_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro I hI
  have hc := ((mem_trees T _).mp hT).channels_intervals (interval_univ m) hI
  rw [shifted_channel D ε I hc.1 hc.2.1]

open Filter Topology

private theorem channel_product_continuous (D : Finset (Fin m) → ℝ) (L : List (Finset (Fin m)))
    (hn : ∀ I ∈ L, D I ≠ 0) :
    ContinuousAt (fun e : ℝ => (L.map (fun I => ((D I : ℂ) + (e : ℂ) * Complex.I)⁻¹)).prod) 0 := by
  induction L with
  | nil => exact continuousAt_const
  | cons I tail ih =>
    simp only [List.map_cons, List.prod_cons]
    apply ContinuousAt.mul _ (ih (fun J hJ => hn J (List.mem_cons_of_mem _ hJ)))
    apply ContinuousAt.inv₀
    · fun_prop
    · simpa using hn I (List.mem_cons_self ..)

/-- The positive-regulator limit exists off the physical poles, even when
the unregulated denominator of some disconnected intermediate subset vanishes. -/
theorem measured_limit (hm : 0 < m) (D : Finset (Fin m) → ℝ) (hD : AdditiveOn (lineGraph m) D Finset.univ)
    (hn : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → D I ≠ 0) :
    Tendsto (measured D) (𝓝[>] (0 : ℝ)) (𝓝 (amplitude (fun I => (D I : ℂ)) Finset.univ)) := by
  have heq : measured D =ᶠ[𝓝[>] (0 : ℝ)]
      (fun e : ℝ => amplitude (fun I => (D I : ℂ) + (e : ℂ) * Complex.I) Finset.univ) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact regulated_trace hm D he hD
  apply (tendsto_congr' heq).mpr
  apply tendsto_finset_sum
  intro T hT
  simp only [diagramWeight_eq_prod]
  have h := channel_product_continuous D T.channels (fun I hI => by
    obtain ⟨hs, hi, hp⟩ := ((mem_trees T _).mp hT).channels_intervals (interval_univ m) hI
    exact hn I hs hp.ne hi)
  simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- Off-pole real kinematics of any signature, with the denominators on the right
calculated as momentum squares directly from the null external legs. -/
theorem real_momentum_limit {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hm : 0 < m) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (p : Fin (m+1) → V)
    (hsym : ∀ x y, B x y = B y x) (hnull : ∀ i, B (p i) (p i) = 0)
    (hn : ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → Interval I → Kinematics.routedSquare B p I ≠ 0) :
    Tendsto (measured (slack (Kinematics.fixed (Kinematics.mandelstam B p))
      (Kinematics.adjacent (Kinematics.mandelstam B p)))) (𝓝[>] (0 : ℝ))
      (𝓝 (amplitude (fun I => (Kinematics.routedSquare B p I : ℂ)) Finset.univ)) := by
  let D := slack (Kinematics.fixed (Kinematics.mandelstam B p)) (Kinematics.adjacent (Kinematics.mandelstam B p))
  have hchannel (I : Finset (Fin m)) (hs : I.Nonempty) (hi : Interval I) :
      D I = Kinematics.routedSquare B p I := Kinematics.slack_eq_routedSquare B p hsym hnull I hs hi
  have he : amplitude (fun I => (D I : ℂ)) Finset.univ =
      amplitude (fun I => (Kinematics.routedSquare B p I : ℂ)) Finset.univ := by
    apply Finset.sum_congr rfl
    intro T hT
    simp only [diagramWeight_eq_prod]
    apply congrArg List.prod
    apply List.map_congr_left
    intro I hI
    obtain ⟨hs,hi,_⟩ := ((mem_trees T _).mp hT).channels_intervals (interval_univ m) hI
    rw [hchannel I hs hi]
  rw [← he]
  apply measured_limit hm D (slack_additive _ _)
  intro I hs hp hi
  rw [hchannel I hs hi]
  exact hn I hs hp hi

end
end MarkovScattering.RegulatedPlanar
