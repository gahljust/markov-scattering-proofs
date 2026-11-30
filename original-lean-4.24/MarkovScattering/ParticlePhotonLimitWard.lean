import MarkovScattering.ParticleDiracLineResponse

/-! Ward cancellation inside the same subset recursion as the sourced inverse. -/
namespace MarkovScattering.ParticlePhoton.Limit

open Matrix ParticleDiracLine
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

def someLabel : J ↪ Option J := ⟨some, Option.some_injective _⟩

def unmarkedSet (S : Finset J) : Finset (Option J) := S.map someLabel

def markedSet (S : Finset J) : Finset (Option J) := insert none (unmarkedSet S)

omit [Fintype J] [DecidableEq J] in
private theorem none_not_mem (S : Finset J) : none ∉ unmarkedSet S := by
  simp [unmarkedSet, someLabel]

omit [Fintype J] in
private theorem erase_unmarked (S : Finset J) (j : J) :
    (unmarkedSet S).erase (some j) = unmarkedSet (S.erase j) := by
  exact (Finset.map_erase someLabel S j).symm

omit [Fintype J] in
private theorem erase_marked (S : Finset J) (j : J) :
    (markedSet S).erase (some j) = markedSet (S.erase j) := by
  rw [markedSet, Finset.erase_insert_of_ne (by simp), erase_unmarked, markedSet]

omit [Fintype J] in
private theorem unmarked_rec (G : Finset (Option J) → SpinMatrix) (K : SpinMatrix)
    (V : J → SpinMatrix) (u : Spinor) (S : Finset J) (hS : S.Nonempty) :
    responseOrders G (Option.elim' K V) u (unmarkedSet S) =
      G (unmarkedSet S) *ᵥ (∑ j ∈ S, V j *ᵥ responseOrders G (Option.elim' K V) u
        (unmarkedSet (S.erase j))) := by
  have ht : (unmarkedSet S).Nonempty := hS.map
  rw [responseOrders_nonempty _ _ _ _ ht]
  congr 1
  change (∑ j ∈ S.map someLabel, _) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  change V j *ᵥ responseOrders G (Option.elim' K V) u ((unmarkedSet S).erase (some j)) = _
  rw [erase_unmarked]

omit [Fintype J] in
private theorem marked_rec (G : Finset (Option J) → SpinMatrix) (K : SpinMatrix)
    (V : J → SpinMatrix) (u : Spinor) (S : Finset J) :
    responseOrders G (Option.elim' K V) u (markedSet S) = G (markedSet S) *ᵥ
      (K *ᵥ responseOrders G (Option.elim' K V) u (unmarkedSet S) +
        ∑ j ∈ S, V j *ᵥ responseOrders G (Option.elim' K V) u (markedSet (S.erase j))) := by
  have ht : (markedSet S).Nonempty := ⟨none, by simp [markedSet]⟩
  rw [responseOrders_nonempty _ _ _ _ ht]
  congr 1
  change (∑ j ∈ insert none (unmarkedSet S), _) = _
  have he : (markedSet S).erase none = unmarkedSet S := Finset.erase_insert (none_not_mem S)
  rw [Finset.sum_insert (none_not_mem S), he]
  congr 1
  change (∑ j ∈ S.map someLabel, _) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  change V j *ᵥ responseOrders G (Option.elim' K V) u ((markedSet S).erase (some j)) = _
  rw [erase_marked]

/-- Marked and unmarked cells agree up to the marked charge at every proper
subset. At the final amputated cell the marked response has the outgoing
kinetic factor. The shifted resolvents use the unscaled marked momentum. -/
theorem subset_ward_factor (G : Finset (Option J) → SpinMatrix) (D : Finset J → SpinMatrix)
    (c : ℂ) (K : SpinMatrix) (V : J → SpinMatrix) (u : Spinor)
    (h0 : D ∅ *ᵥ u = 0)
    (hU : ∀ S, S.Nonempty → D S * G (unmarkedSet S) = 1)
    (hM : ∀ S, S ≠ Finset.univ → G (markedSet S) * (D S + K) = 1)
    (hTop : G (markedSet Finset.univ) = 1) :
    responseOrders G (Option.elim' (c • K) V) u (markedSet Finset.univ) =
      c • ((D Finset.univ + K) *ᵥ
        responseOrders G (Option.elim' (c • K) V) u (unmarkedSet Finset.univ)) := by
  let U (S : Finset J) := responseOrders G (Option.elim' (c • K) V) u (unmarkedSet S)
  let M (S : Finset J) := responseOrders G (Option.elim' (c • K) V) u (markedSet S)
  have hD (S : Finset J) : D S *ᵥ U S = ∑ j ∈ S, V j *ᵥ U (S.erase j) := by
    by_cases hS : S.Nonempty
    · change D S *ᵥ responseOrders G (Option.elim' (c • K) V) u (unmarkedSet S) = _
      rw [unmarked_rec G _ V u S hS, mulVec_mulVec, hU S hS, one_mulVec]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
      simpa [U, unmarkedSet] using h0
  have hrec (S : Finset J) (ih : ∀ j ∈ S, M (S.erase j) = c • U (S.erase j)) :
      M S = c • ((G (markedSet S) * (D S + K)) *ᵥ U S) := by
    unfold M
    rw [marked_rec]
    change G (markedSet S) *ᵥ ((c • K) *ᵥ U S + ∑ j ∈ S, V j *ᵥ M (S.erase j)) = _
    have hsum : (∑ j ∈ S, V j *ᵥ M (S.erase j)) = ∑ j ∈ S, c • (V j *ᵥ U (S.erase j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih j hj, mulVec_smul]
    rw [hsum, ← Finset.smul_sum, ← hD, smul_mulVec, ← smul_add, mulVec_smul,
      ← mulVec_mulVec, add_mulVec, add_comm (K *ᵥ U S)]
  have he (S : Finset J) (j : J) : S.erase j ≠ Finset.univ := by
    intro h
    have hj : j ∈ S.erase j := h ▸ Finset.mem_univ j
    simp at hj
  have hp (S : Finset J) : S ≠ Finset.univ → M S = c • U S := by
    refine Finset.strongInductionOn S fun S ih hS => ?_
    rw [hrec S (fun j hj => ih _ (Finset.erase_ssubset hj) (he S j)), hM S hS, one_mulVec]
  change M Finset.univ = _
  rw [hrec _ (fun j _ => hp _ (he _ j)), hTop, one_mul]

@[simp] theorem markedSet_univ : markedSet (Finset.univ : Finset J) = Finset.univ := by
  ext j
  cases j <;> simp [markedSet, unmarkedSet, someLabel]

omit [Fintype J] [DecidableEq J] in
theorem sourceMomentum_unmarked (p k : Momentum) (q : J → Momentum) (S : Finset J) :
    sourceMomentum p (Option.elim' k q) (unmarkedSet S) = sourceMomentum p q S := by
  rw [sourceMomentum, unmarkedSet, Finset.sum_map]
  rfl

omit [Fintype J] in
theorem sourceMomentum_marked (p k : Momentum) (q : J → Momentum) (S : Finset J) :
    sourceMomentum p (Option.elim' k q) (markedSet S) = sourceMomentum p q S + k := by
  rw [sourceMomentum, markedSet, Finset.sum_insert (none_not_mem S), unmarkedSet, Finset.sum_map]
  change p + (k + ∑ j ∈ S, q j) = (p + ∑ j ∈ S, q j) + k
  abel

/-- Direct Ward identity for the physical source after both endpoint cells
are amputated. The marked gate is the charge times the momentum slash. -/
theorem sourcedInverse_longitudinal_zero (m c : ℂ) (p k : Momentum)
    (q : J → Momentum) (V : J → SpinMatrix) (u v : Spinor)
    (hin : freeKinetic p m *ᵥ u = 0)
    (hout : v ᵥ* freeKinetic (sourceMomentum p q Finset.univ + k) m = 0)
    (hreg : ∀ S : Finset (Option J), S ≠ ∅ → S ≠ Finset.univ →
      virtuality (sourceMomentum p (Option.elim' k q) S) m ≠ 0) :
    let D := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p (Option.elim' k q) S) m)
    let W := affineSource (Option.elim' (c • slash k) V)
    v ⬝ᵥ (fun i : Fin 4 => ((sourcedKinetic D W)⁻¹ *ᵥ sourceBoundary u)
      (i, Finset.univ)) = 0 := by
  dsimp only
  let D := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p (Option.elim' k q) S) m)
  let G := amputatedDiagonal (fun S => freePropagator (sourceMomentum p (Option.elim' k q) S) m)
  let D₀ S := freeKinetic (sourceMomentum p q S) m
  have hDG (S : Finset (Option J)) : D S * G S = 1 := by
    by_cases h : S = ∅ ∨ S = Finset.univ
    · simp [D,G,amputatedDiagonal,h]
    · simp only [D,G,amputatedDiagonal,if_neg h]
      exact (freePropagator_inverse _ _ (hreg S (fun he => h (.inl he)) (fun he => h (.inr he)))).1
  have hD : D ∅ = 1 := by simp [D,amputatedDiagonal]
  change v ⬝ᵥ (fun i => ((sourcedKinetic D (affineSource (Option.elim' (c • slash k) V)))⁻¹ *ᵥ
    sourceBoundary u) (i, Finset.univ)) = 0
  rw [affineSourcedInverse_eq_orders D G _ u hDG hD]
  have hU (S : Finset J) (hS : S.Nonempty) : D₀ S * G (unmarkedSet S) = 1 := by
    have hNe : unmarkedSet S ≠ ∅ := (Finset.Nonempty.map hS).ne_empty
    have hTop : unmarkedSet S ≠ Finset.univ := by
      intro he
      exact none_not_mem S (he ▸ Finset.mem_univ none)
    simpa only [D,amputatedDiagonal,if_neg (not_or.mpr ⟨hNe,hTop⟩), sourceMomentum_unmarked, D₀]
      using hDG (unmarkedSet S)
  have shift (S : Finset J) : D₀ S + slash k =
      freeKinetic (sourceMomentum p (Option.elim' k q) (markedSet S)) m := by
    rw [sourceMomentum_marked]
    exact ((sub_eq_iff_eq_add.mp (kinetic_shift _ k m)).trans (add_comm _ _)).symm
  have hM (S : Finset J) (hS : S ≠ Finset.univ) : G (markedSet S) * (D₀ S + slash k) = 1 := by
    have hNe : markedSet S ≠ ∅ := Finset.Nonempty.ne_empty ⟨none, by simp [markedSet]⟩
    have hTop : markedSet S ≠ Finset.univ := by
      intro he
      apply hS
      ext j
      have hm : some j ∈ markedSet S := he ▸ Finset.mem_univ _
      simpa [markedSet,unmarkedSet,someLabel] using hm
    rw [shift]
    simp only [G, amputatedDiagonal, if_neg (not_or.mpr ⟨hNe,hTop⟩)]
    exact (freePropagator_inverse _ _ (hreg _ hNe hTop)).2
  have hTop : G (markedSet (Finset.univ : Finset J)) = 1 := by simp [G,amputatedDiagonal]
  have factor := subset_ward_factor G D₀ c (slash k) V u
    (by simpa [D₀,sourceMomentum] using hin) hU hM hTop
  change v ⬝ᵥ responseOrders G (Option.elim' (c • slash k) V) u Finset.univ = 0
  rw [← markedSet_univ, factor, shift, sourceMomentum_marked, dotProduct_smul,
    dotProduct_mulVec, hout, zero_dotProduct, smul_zero]

end
end MarkovScattering.ParticlePhoton.Limit
