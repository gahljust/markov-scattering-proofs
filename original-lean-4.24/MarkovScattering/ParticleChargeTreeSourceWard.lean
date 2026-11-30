import MarkovScattering.ParticlePhotonLimitWard
import MarkovScattering.ParticleRootPhotonCrossed

/-! Ward identities at every label of the canonical sourced inverse.
Relabeling transports the same subset response to a representation where
the chosen label is `Option.none`. No chronological re-marking of the
older `photonObserve` schedule is required or proved. -/
namespace MarkovScattering.ParticleDiracLine

open scoped BigOperators Matrix

noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [Fintype B] in
/-- The order sum is equivariant under any injective relabeling of the
active labels, without selecting a preferred order or mark. -/
theorem responseOrders_relabel (e : A ↪ B) (G : Finset B → SpinMatrix)
    (V : B → SpinMatrix) (u : Spinor) (S : Finset A) :
    responseOrders (fun T => G (T.map e)) (V ∘ e) u S =
      responseOrders G V u (S.map e) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · rw [responseOrders_nonempty _ _ _ _ hS, responseOrders_nonempty _ _ _ _ (hS.map (f := e))]
      congr 1
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [Function.comp_apply]
      rw [← Finset.map_erase, ih _ (Finset.erase_ssubset hj)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem sourceMomentum_relabel (e : A ↪ B) (p : Momentum) (q : B → Momentum) (S : Finset A) :
    sourceMomentum p (q ∘ e) S = sourceMomentum p q (S.map e) := by
  simp [sourceMomentum, Finset.sum_map, Function.comp_apply]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem sourceMomentum_equiv (e : A ≃ B) (p : Momentum) (q : B → Momentum) (S : Finset A) :
    sourceMomentum p (q ∘ e) S = sourceMomentum p q (S.map e.toEmbedding) :=
  sourceMomentum_relabel e.toEmbedding p q S

def sourcePropagator (m : ℂ) (p : Momentum) (q : A → Momentum) (S : Finset A) : SpinMatrix :=
  amputatedDiagonal (fun T => freePropagator (sourceMomentum p q T) m) S

/-- The full, contracted affine sourced inverse with two amputated exterior
cells. Independent vertex matrices allow direct statements of Ward
replacement and linearity. -/
def sourcedLine (m : ℂ) (p : Momentum) (q : A → Momentum)
    (V : A → SpinMatrix) (u v : Spinor) : ℂ :=
  let D := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p q S) m)
  v ⬝ᵥ (fun i => ((sourcedKinetic D (affineSource V))⁻¹ *ᵥ sourceBoundary u) (i,Finset.univ))

theorem sourcedLine_eq_orders (m : ℂ) (p : Momentum) (q : A → Momentum)
    (V : A → SpinMatrix) (u v : Spinor)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0) :
    sourcedLine m p q V u v = v ⬝ᵥ responseOrders (sourcePropagator m p q) V u Finset.univ := by
  dsimp only [sourcedLine]
  rw [affineSourcedInverse_eq_orders _ (sourcePropagator m p q)]
  · intro S
    by_cases h : S = ∅ ∨ S = Finset.univ
    · simp [amputatedDiagonal, sourcePropagator, h]
    · push_neg at h
      simp only [amputatedDiagonal, sourcePropagator, if_neg (not_or.mpr h)]
      exact (freePropagator_inverse _ _ (hreg S h.1 h.2)).1
  · simp [amputatedDiagonal]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
private theorem map_ne_empty (e : A ↪ B) (S : Finset A) (h : S ≠ ∅) : S.map e ≠ ∅ :=
  ((Finset.nonempty_iff_ne_empty.mpr h).map (f := e)).ne_empty

omit [DecidableEq A] [DecidableEq B] in
private theorem map_ne_top (e : A ≃ B) (S : Finset A) (h : S ≠ Finset.univ) :
    S.map e.toEmbedding ≠ Finset.univ := by
  intro hh
  apply h
  exact Finset.map_injective e.toEmbedding (hh.trans (Finset.map_univ_equiv e).symm)

private theorem sourcePropagator_equiv (e : A ≃ B) (m : ℂ) (p : Momentum) (q : B → Momentum) :
    sourcePropagator m p (q ∘ e) = fun S => sourcePropagator m p q (S.map e.toEmbedding) := by
  funext S
  have hm := sourceMomentum_relabel e.toEmbedding p q S
  by_cases h : S = ∅ ∨ S = Finset.univ
  · rcases h with (rfl|rfl)
    · simp [sourcePropagator, amputatedDiagonal]
    · simp [sourcePropagator, amputatedDiagonal, Finset.map_univ_equiv]
  · push_neg at h
    simp only [sourcePropagator, amputatedDiagonal, if_neg (not_or.mpr h),
      if_neg (not_or.mpr ⟨map_ne_empty _ _ h.1, map_ne_top e S h.2⟩)]
    exact congrArg (fun P => freePropagator P m) hm

theorem sourcedLine_equiv (e : A ≃ B) (m : ℂ) (p : Momentum) (q : B → Momentum)
    (V : B → SpinMatrix) (u v : Spinor)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0) :
    sourcedLine m p (q ∘ e) (V ∘ e) u v = sourcedLine m p q V u v := by
  have hr (S : Finset A) (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
      virtuality (sourceMomentum p (q ∘ e) S) m ≠ 0 := by
    rw [sourceMomentum_equiv e p q S]
    exact hreg _ (map_ne_empty _ _ h₀) (map_ne_top e S h₁)
  rw [sourcedLine_eq_orders _ _ _ _ _ _ hr, sourcedLine_eq_orders _ _ _ _ _ _ hreg,
    sourcePropagator_equiv e]
  change (v ⬝ᵥ responseOrders (fun S => sourcePropagator m p q (S.map e.toEmbedding))
    (V ∘ e.toEmbedding) u Finset.univ) = _
  rw [responseOrders_relabel, Finset.map_univ_equiv]

/-- Ward cancellation for any label of the same amputated sourced
inverse. The marked vertex need only equal the given momentum slash
times a scalar. Other vertices are arbitrary fixed Dirac matrices. -/
theorem sourcedLine_ward_any (j : A) (m c : ℂ) (p : Momentum) (q : A → Momentum)
    (V : A → SpinMatrix) (u v : Spinor)
    (hj : V j = c • slash (q j))
    (hin : freeKinetic p m *ᵥ u = 0)
    (hout : v ᵥ* freeKinetic (sourceMomentum p q Finset.univ) m = 0)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0) :
    sourcedLine m p q V u v = 0 := by
  classical
  let e := Equiv.optionSubtypeNe j
  let q₀ : {x : A // x ≠ j} → Momentum := fun x => q x.val
  let V₀ : {x : A // x ≠ j} → SpinMatrix := fun x => V x.val
  have hq : q ∘ e = Option.elim' (q j) q₀ := by
    funext x
    cases x <;> rfl
  have hV : V ∘ e = Option.elim' (c • slash (q j)) V₀ := by
    funext x
    cases x with
    | none => exact hj
    | some x => rfl
  rw [← sourcedLine_equiv e m p q V u v hreg, hq, hV]
  have hr (S : Finset (Option {x : A // x ≠ j})) (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
      virtuality (sourceMomentum p (Option.elim' (q j) q₀) S) m ≠ 0 := by
    rw [← hq, sourceMomentum_equiv e p q S]
    exact hreg _ (map_ne_empty _ _ h₀) (map_ne_top e S h₁)
  have hend : sourceMomentum p q₀ Finset.univ + q j = sourceMomentum p q Finset.univ := by
    rw [← ParticlePhoton.Limit.sourceMomentum_marked, ← hq, sourceMomentum_equiv e]
    rw [ParticlePhoton.Limit.markedSet_univ, Finset.map_univ_equiv]
  exact ParticlePhoton.Limit.sourcedInverse_longitudinal_zero m c p (q j) q₀ V₀ u v hin
    (hend ▸ hout) hr

omit [Fintype A] in
private theorem responseWord_update_not_mem (G : Finset A → SpinMatrix) (V : A → SpinMatrix)
    (j : A) (X : SpinMatrix) (u : Spinor) (w : List A) (hj : j ∉ w) :
    responseWord G (Function.update V j X) u w = responseWord G V u w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he : a ≠ j := fun h => hj (h ▸ List.mem_cons_self)
    have ht : j ∉ w := fun h => hj (List.mem_cons_of_mem _ h)
    simp only [responseWord, Function.update_of_ne he, ih ht]

omit [Fintype A] in
private theorem responseWord_update_linear (G : Finset A → SpinMatrix) (V : A → SpinMatrix)
    (j : A) (X Y : SpinMatrix) (c : ℂ) (u : Spinor)
    (w : List A) (hn : w.Nodup) (hj : j ∈ w) :
    responseWord G (Function.update V j (X+c • Y)) u w =
      responseWord G (Function.update V j X) u w +
      c • responseWord G (Function.update V j Y) u w := by
  induction w with
  | nil => simp at hj
  | cons a w ih =>
    by_cases he : a = j
    · subst a
      have haway := (List.nodup_cons.mp hn).1
      simp only [responseWord, Function.update_self, responseWord_update_not_mem G V j _ u w haway,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
    · have htail : j ∈ w := (List.mem_cons.mp hj).resolve_left (Ne.symm he)
      simp only [responseWord, Function.update_of_ne he, ih (List.nodup_cons.mp hn).2 htail,
        Matrix.mulVec_add, Matrix.mulVec_smul]

/-- Linearity at a fixed labelled insertion of the same canonical source.
All other local vertex matrices are held fixed. -/
theorem sourcedLine_update_linear (j : A) (m : ℂ) (p : Momentum) (q : A → Momentum)
    (V : A → SpinMatrix) (X Y : SpinMatrix) (c : ℂ) (u v : Spinor)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0) :
    sourcedLine m p q (Function.update V j (X+c • Y)) u v =
    sourcedLine m p q (Function.update V j X) u v +
      c * sourcedLine m p q (Function.update V j Y) u v := by
  simp only [sourcedLine_eq_orders _ _ _ _ _ _ hreg]
  have he : responseOrders (sourcePropagator m p q) (Function.update V j (X+c • Y)) u Finset.univ =
      responseOrders (sourcePropagator m p q) (Function.update V j X) u Finset.univ +
      c • responseOrders (sourcePropagator m p q) (Function.update V j Y) u Finset.univ := by
    unfold responseOrders
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hnd,hfull⟩ := (mem_orders _ _).mp hw
    exact responseWord_update_linear _ _ _ _ _ _ _ _ hnd
      (List.mem_toFinset.mp (hfull ▸ Finset.mem_univ j))
  rw [he, dotProduct_add, dotProduct_smul]
  rfl

/-- This gauge shift modifies only the selected vertex in the original,
unrelabelled sourced kinetic matrix. -/
theorem sourcedLine_gauge_any (j : A) (m c : ℂ) (p : Momentum) (q : A → Momentum)
    (V : A → SpinMatrix) (u v : Spinor)
    (hin : freeKinetic p m *ᵥ u = 0)
    (hout : v ᵥ* freeKinetic (sourceMomentum p q Finset.univ) m = 0)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0) :
    sourcedLine m p q (Function.update V j (V j+c • slash (q j))) u v =
      sourcedLine m p q V u v := by
  have hz := sourcedLine_ward_any j m 1 p q (Function.update V j (slash (q j))) u v
    (by simp) hin hout hreg
  rw [sourcedLine_update_linear _ _ _ _ _ _ _ _ _ _ hreg, hz]
  simp

/-- An open Lorentz index of the same sourced inverse at any selected
incident label. Free Lorentz indices at other labels are frozen in V. -/
def sourcedPolarizationMap (j : A) (m c : ℂ) (p : Momentum) (q : A → Momentum)
    (V : A → SpinMatrix) (u v : Spinor)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0) :
    Momentum →ₗ[ℂ] ℂ where
  toFun ε := sourcedLine m p q (Function.update V j (c • slash ε)) u v
  map_add' ε η := by
    rw [slash_add, smul_add, show c • slash η = (1 : ℂ) • (c • slash η) by simp,
      sourcedLine_update_linear _ _ _ _ _ _ _ _ _ _ hreg, one_mul, one_smul]
  map_smul' a ε := by
    have he : c • slash (a • ε) = (0 : SpinMatrix) + a • (c • slash ε) := by
      rw [slash_smul, zero_add, smul_comm]
    rw [he, sourcedLine_update_linear _ _ _ _ _ _ _ _ _ _ hreg]
    have hz := sourcedLine_update_linear j m p q V 0 0 1 u v hreg
    simp only [smul_zero, add_zero, one_mul] at hz
    have hz' : sourcedLine m p q (Function.update V j 0) u v = 0 := by
      linear_combination hz.symm
    simp [hz']

/-- The local Ward sum in Lorentz components for the same affine source.
This is the endpoint condition used in a multiple-exchange contraction. -/
theorem sourcedPolarization_basis_ward (j : A) (m c : ℂ) (p : Momentum) (q : A → Momentum)
    (V : A → SpinMatrix) (u v : Spinor)
    (hin : freeKinetic p m *ᵥ u = 0)
    (hout : v ᵥ* freeKinetic (sourceMomentum p q Finset.univ) m = 0)
    (hreg : ∀ S, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0) :
    (∑ i : Fin 4, sourcedLine m p q
      (Function.update V j (c • slash (Pi.single i 1))) u v * q j i) = 0 := by
  let L := sourcedPolarizationMap j m c p q V u v hreg
  have hε : (∑ i : Fin 4, q j i • (Pi.single i 1 : Momentum)) = q j := by
    rw [← Finset.univ_sum_single (q j)]
    apply Finset.sum_congr rfl
    intro i _
    funext l
    by_cases h : l = i <;> simp [Pi.single_apply,h]
  change (∑ i : Fin 4, L (Pi.single i 1) * q j i) = 0
  have he : (∑ i : Fin 4, L (Pi.single i 1) * q j i) = L (q j) := by
    conv_rhs => rw [← hε, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact mul_comm _ _
  rw [he]
  exact sourcedLine_ward_any j m c p q _ u v (by simp) hin hout hreg

open WordChain in
/-- The same positive folded prefix kernel measures the full contracted
source response for every polarization. Its Ward replacement vanishes
for any label, including at mixed signs of the regular internal gaps. -/
theorem real_marked_prefix_ward_any {n : ℕ} (hn : 0 < n) (j : Fin n)
    (p : RealFour) (k : Fin n → RealFour) (m : ℝ) (c : ℂ) (ε : Fin n → Momentum)
    (u v : Spinor)
    (hin : freeKinetic (realFour p) (m : ℂ) *ᵥ u = 0)
    (hout : v ᵥ* freeKinetic (realFour (realRouted p k Finset.univ)) (m : ℂ) = 0)
    (hreg : ∀ S, S.Nonempty → S ≠ Finset.univ → realGap (realRouted p k S) m ≠ 0) :
    let X := fun S => realGap (realRouted p k S) m
    let C := foldedClock X
    let D := fun S => |X S|
    let P := fun S => sourceMomentum (realFour p) (fun j => realFour (k j)) S
    let N := fun S => if X S < 0 then -freeNumerator (P S) (m : ℂ) else freeNumerator (P S) (m : ℂ)
    let V := fun i => slash (Function.update ε j (c • realFour (k j)) i)
    (∑ w ∈ leaves n, (↑(mass D C w / C^(n-1)) : ℂ) * (v ⬝ᵥ leafSpinMark N V u w)) = 0 := by
  let ε' := Function.update ε j (c • realFour (k j))
  have he := (real_dirac_marked_prefix hn p k m ε' u v hreg).2
  refine he.symm.trans ?_
  change sourcedLine (m : ℂ) (realFour p) (fun i => realFour (k i))
    (fun i => slash (ε' i)) u v = 0
  apply sourcedLine_ward_any j _ c
  · simp [ε', slash_smul]
  · exact hin
  · rwa [real_source_routing]
  · intro S hs ht
    rw [real_source_virtuality]
    exact Complex.ofReal_ne_zero.mpr (hreg S (Finset.nonempty_iff_ne_empty.mpr hs) ht)


end
end MarkovScattering.ParticleDiracLine
