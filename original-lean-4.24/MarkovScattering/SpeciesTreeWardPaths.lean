import MarkovScattering.SpeciesTreeWard

/-! The on-shell currents are constructed by recursive causal propagation.
No null vectors or precomputed amplitudes are inputs to the scalar Ward result. -/

namespace MarkovScattering.SpeciesTree.Ward

open Matrix

noncomputable section

section Causal

variable {P : Type*} [Fintype P] [DecidableEq P]

def RankCausal (rank : P → ℕ) (Q : Matrix P P ℂ) : Prop :=
  ∀ s t, s ≠ t → rank t ≤ rank s → Q s t = 0

def lower (rank : P → ℕ) (t : P) : Finset P :=
  Finset.univ.filter (fun s => rank s < rank t)

/-- Incoming current with unit initial wave and ordinary inverse diagonal
weights on the internal scalar line. The recurrence is strictly causal. -/
def leftCurrent (rank : P → ℕ) (Q : Matrix P P ℂ) (source t : P) : ℂ :=
  if t = source then 1 else
    -(∑ s ∈ (lower rank t).attach, leftCurrent rank Q source s.val * Q s.val t) / Q t t
termination_by rank t
decreasing_by exact (Finset.mem_filter.mp s.property).2

theorem leftCurrent_source (rank : P → ℕ) (Q : Matrix P P ℂ) (s : P) :
    leftCurrent rank Q s s = 1 := by
  rw [leftCurrent,if_pos rfl]

theorem leftCurrent_rec (rank : P → ℕ) (Q : Matrix P P ℂ) (s t : P) (h : t ≠ s) :
    leftCurrent rank Q s t = -(∑ u ∈ lower rank t, leftCurrent rank Q s u * Q u t) / Q t t := by
  rw [leftCurrent,if_neg h]
  apply congrArg (fun z : ℂ => -z / Q t t)
  exact Finset.sum_attach (lower rank t) (fun u => leftCurrent rank Q s u * Q u t)

private theorem vecMul_causal (rank : P → ℕ) (Q : Matrix P P ℂ)
    (hq : RankCausal rank Q) (v : P → ℂ) (t : P) :
    (v ᵥ* Q) t = (∑ s ∈ lower rank t, v s * Q s t) + v t * Q t t := by
  change (∑ s, v s * Q s t) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
  congr 1
  symm
  refine Finset.sum_subset ?_ ?_
  · intro s hs
    have h := (Finset.mem_filter.mp hs).2
    exact Finset.mem_erase.mpr ⟨fun he => (Nat.lt_irrefl _) (he ▸ h),Finset.mem_univ _⟩
  · intro s hs hnot
    have hnot' : rank t ≤ rank s := by
      simpa [lower] using hnot
    rw [hq s t (Finset.mem_erase.mp hs).1 hnot',mul_zero]

theorem leftCurrent_onShell (rank : P → ℕ) (Q : Matrix P P ℂ) (s : P)
    (causal : RankCausal rank Q) (minimal : rank s = 0) (onShell : Q s s = 0)
    (offShell : ∀ t, t ≠ s → Q t t ≠ 0) :
    leftCurrent rank Q s ᵥ* Q = 0 := by
  funext t
  rw [vecMul_causal rank Q causal]
  by_cases h : t = s
  · subst t
    simp [lower,minimal,onShell]
  · conv_lhs => arg 2; arg 1; rw [leftCurrent_rec rank Q s t h]
    rw [div_mul_cancel₀ _ (offShell t h),add_neg_cancel]
    rfl

/-- Outgoing wave constructed with the reversed rank. Transposition
retains the ordered tensor coefficient for each original transition. -/
def rightCurrent (rank : P → ℕ) (bound : ℕ) (Q : Matrix P P ℂ) (t : P) : P → ℂ :=
  leftCurrent (fun s => bound-rank s) Qᵀ t

theorem rightCurrent_onShell (rank : P → ℕ) (bound : ℕ) (Q : Matrix P P ℂ) (t : P)
    (causal : RankCausal rank Q) (upper : ∀ s, rank s ≤ bound) (maximal : rank t = bound)
    (onShell : Q t t = 0) (offShell : ∀ s, s ≠ t → Q s s ≠ 0) :
    Q *ᵥ rightCurrent rank bound Q t = 0 := by
  rw [rightCurrent,← vecMul_transpose]
  apply leftCurrent_onShell
  · intro s u h hle
    change Q u s = 0
    apply causal _ _ (Ne.symm h)
    have hS := upper s
    have hU := upper u
    dsimp only at hle
    omega
  · simp [maximal]
  · exact onShell
  · exact offShell

end Causal

section Subsets

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def SubsetCausal (X : Matrix (PhotonState J) (PhotonState J) ℂ) : Prop :=
  ∀ S T, ¬ S ⊆ T → X S T = 0

private theorem SubsetCausal.mul {X Y : Matrix (PhotonState J) (PhotonState J) ℂ}
    (hX : SubsetCausal X) (hY : SubsetCausal Y) : SubsetCausal (X*Y) := by
  intro S T h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro U _
  by_cases hSU : S ⊆ U
  · rw [hY U T (fun hUT => h (hSU.trans hUT)),mul_zero]
  · rw [hX S U hSU,zero_mul]

private theorem SubsetCausal.diag {X Y : Matrix (PhotonState J) (PhotonState J) ℂ}
    (hX : SubsetCausal X) (hY : SubsetCausal Y) (S : PhotonState J) :
    (X*Y) S S = X S S * Y S S := by
  rw [Matrix.mul_apply,Finset.sum_eq_single S]
  · intro T _ hne
    by_cases hST : S ⊆ T
    · rw [hY T S (fun hTS => hne (Finset.Subset.antisymm hTS hST)),mul_zero]
    · rw [hX S T hST,zero_mul]
  · simp

omit [Fintype I] in
private theorem coupled_causal (p : I → ℂ) (q e : J → I → ℂ) (μ : I) :
    SubsetCausal (coupled p q e μ) := by
  intro S T h
  have hne : S ≠ T := fun he => h (he ▸ Finset.Subset.refl _)
  simp only [coupled,kineticDiagonal,potential,Pi.add_apply,Matrix.add_apply,
    Matrix.diagonal_apply_ne _ hne,zero_add,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hj : ¬ (j ∉ S ∧ insert j S = T) := fun he =>
    h (he.2 ▸ Finset.subset_insert _ _)
  simp [insertPhoton,hj]

omit [Fintype I] in
private theorem coupled_diagonal (p : I → ℂ) (q e : J → I → ℂ) (μ : I) (S : PhotonState J) :
    coupled p q e μ S S = momentum p q S μ := by
  simp [coupled,kineticDiagonal,potential,insertPhoton,Matrix.sum_apply]

theorem kinetic_causal (g : I → I → ℂ) (m : ℂ) (p : I → ℂ) (q e : J → I → ℂ) :
    RankCausal Finset.card (kinetic g m (coupled p q e)) := by
  intro S T hne hcard
  have hsub : ¬ S ⊆ T := fun he =>
    hne (Finset.eq_of_subset_of_card_le he hcard)
  simp only [kinetic,contract,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.one_apply_ne hne,smul_zero,sub_zero]
  apply Finset.sum_eq_zero
  intro μ _
  apply Finset.sum_eq_zero
  intro ν _
  rw [SubsetCausal.mul (coupled_causal p q e μ) (coupled_causal p q e ν) S T hsub,smul_zero]

/-- Ordinary free inverse scalar propagator at the momentum of one subset. -/
def virtuality (g : I → I → ℂ) (m : ℂ) (p : I → ℂ) (q : J → I → ℂ) (S : PhotonState J) : ℂ :=
  (∑ μ, ∑ ν, g μ ν * momentum p q S μ * momentum p q S ν) - m^2

theorem kinetic_diagonal (g : I → I → ℂ) (m : ℂ) (p : I → ℂ)
    (q e : J → I → ℂ) (S : PhotonState J) :
    kinetic g m (coupled p q e) S S = virtuality g m p q S := by
  simp only [kinetic,contract,virtuality,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.one_apply_eq,smul_eq_mul,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  rw [SubsetCausal.diag (coupled_causal p q e μ) (coupled_causal p q e ν),
    coupled_diagonal,coupled_diagonal,mul_assoc]

def photonAmplitude (g : I → I → ℂ) (m : ℂ) (p k : I → ℂ)
    (q e : J → I → ℂ) (ε : I → ℂ) : ℂ :=
  let A := kinetic g m (coupled p q e)
  let B := kinetic g m (coupled (p+k) q e)
  let l := leftCurrent Finset.card A ∅
  let r := rightCurrent Finset.card (Fintype.card J) B Finset.univ
  l ⬝ᵥ (marked g (coupled p q e) (coupled (p+k) q e) ε *ᵥ r)

/-- The longitudinal amplitude vanishes at every multiplicity for the
ordinary scalar on-shell endpoints and nonzero internal virtualities. -/
theorem photonAmplitude_ward (g : I → I → ℂ) (m : ℂ) (p k : I → ℂ) (q e : J → I → ℂ)
    (onIn : virtuality g m p q ∅ = 0)
    (onOut : virtuality g m (p+k) q Finset.univ = 0)
    (offIn : ∀ S, S ≠ ∅ → virtuality g m p q S ≠ 0)
    (offOut : ∀ S, S ≠ Finset.univ → virtuality g m (p+k) q S ≠ 0) :
    photonAmplitude g m p k q e k = 0 := by
  unfold photonAmplitude
  apply photonSubset_ward
  · apply leftCurrent_onShell _ _ _ (kinetic_causal g m p q e) rfl
    · simpa only [kinetic_diagonal] using onIn
    · simpa only [kinetic_diagonal] using offIn
  · apply rightCurrent_onShell _ _ _ _ (kinetic_causal g m (p+k) q e)
    · exact Finset.card_le_univ
    · exact Finset.card_univ
    · simpa only [kinetic_diagonal] using onOut
    · simpa only [kinetic_diagonal] using offOut

end Subsets
end
end MarkovScattering.SpeciesTree.Ward
