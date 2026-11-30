import MarkovScattering.InteractionSymmetryTriangle
import MarkovScattering.InteractionSymmetryTrace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Covariant channel intensities have a genuine positive-time stochastic
readout, with exact identification and ambiguity statements. -/

namespace MarkovScattering.InteractionSymmetry

open scoped BigOperators
noncomputable section

def doubletEnergy (x : Doublet) : ℝ := x.1^2+x.2^2-x.1*x.2

theorem doubletEnergy_nonneg (x : Doublet) : 0 ≤ doubletEnergy x := by
  unfold doubletEnergy
  nlinarith [sq_nonneg (x.1-x.2), sq_nonneg x.1, sq_nonneg x.2]

theorem doubletEnergy_rotation (x : Doublet) : doubletEnergy (rotation x) = doubletEnergy x := by
  unfold doubletEnergy rotation
  ring

theorem doubletEnergy_reflection (x : Doublet) : doubletEnergy (reflection x) = doubletEnergy x := by
  unfold doubletEnergy reflection
  ring

/-- Three channel intensities. On the standard channel use its invariant
quadratic form, rather than reporting one arbitrary component of a doublet. -/
def intensities (z : ChannelVector) : Fin 3 → ℝ :=
  ![z.1^2, z.2.1^2, doubletEnergy z.2.2]

def Interaction.rate (I : Interaction) (x y : Doublet) : Fin 3 → ℝ :=
  intensities (I.eval x y)

theorem Interaction.rate_nonneg (I : Interaction) (x y : Doublet) (i : Fin 3) :
    0 ≤ I.rate x y i := by
  fin_cases i
  · exact sq_nonneg _
  · exact sq_nonneg _
  · exact doubletEnergy_nonneg _

theorem Interaction.rate_covariant (I : Interaction) (h : I.covariant) (x y : Doublet) :
    I.rate (rotation x) (rotation y) = I.rate x y ∧
      I.rate (reflection x) (reflection y) = I.rate x y := by
  obtain ⟨ht,hs,hv⟩ := h
  constructor
  · funext i
    fin_cases i
    · change I.trivial.eval (rotation x) (rotation y) ^ 2 = _
      rw [ht.1]
      rfl
    · change I.sign.eval (rotation x) (rotation y) ^ 2 = _
      rw [hs.1]
      rfl
    · change doubletEnergy (vectorEval I.first I.second (rotation x) (rotation y)) =
        doubletEnergy (vectorEval I.first I.second x y)
      rw [hv.1, doubletEnergy_rotation]
  · funext i
    fin_cases i
    · change I.trivial.eval (reflection x) (reflection y) ^ 2 = _
      rw [ht.2]
      simp [Interaction.rate, intensities, Interaction.eval]
    · change I.sign.eval (reflection x) (reflection y) ^ 2 = _
      rw [hs.2]
      change ((-1 : ℝ) * I.sign.eval x y) ^ 2 = I.sign.eval x y ^ 2
      ring
    · change doubletEnergy (vectorEval I.first I.second (reflection x) (reflection y)) =
        doubletEnergy (vectorEval I.first I.second x y)
      rw [hv.2, doubletEnergy_reflection]

theorem Interaction.calibration_rates (I : Interaction) (h : I.covariant) :
    I.rate e₁ e₂ =
      ![(I.couplings.1)^2/4, (I.couplings.2.1)^2, (I.couplings.2.2)^2] := by
  unfold Interaction.rate
  rw [I.eval_eq_channelScaling h]
  funext i
  fin_cases i <;>
    simp [split_pureTensor, intensities, channelScaling, e₁, e₂, trivialTensor,
      signTensor, doubletTensor, doubletEnergy] <;> ring

/-- Zero-rate channels are removed before making the strictly positive stationary
chain. A missing channel is reported as zero in the full channel label space. -/
def activeChannels (r : Fin 3 → ℝ) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => 0 < r i)

theorem mem_activeChannels (r : Fin 3 → ℝ) (i : Fin 3) :
    i ∈ activeChannels r ↔ 0 < r i := by simp [activeChannels]

def rateSum (r : Fin 3 → ℝ) : ℝ := ∑ i : activeChannels r, r i

private theorem rateSum_pos (r : Fin 3 → ℝ) (root : activeChannels r) :
    0 < rateSum r :=
  Finset.sum_pos (fun i _ => (mem_activeChannels r i).mp i.property) ⟨root, Finset.mem_univ root⟩

def activeProb (r : Fin 3 → ℝ) (i : activeChannels r) : ℝ := r i / rateSum r

private theorem activeProb_pos (r : Fin 3 → ℝ) (root : activeChannels r) (i : activeChannels r) :
    0 < activeProb r i := div_pos ((mem_activeChannels r i).mp i.property) (rateSum_pos r root)

private theorem activeProb_sum (r : Fin 3 → ℝ) (root : activeChannels r) :
    (∑ i : activeChannels r, activeProb r i) = 1 := by
  simp only [activeProb, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (rateSum_pos r root).ne'

def rateChain (r : Fin 3 → ℝ) (root : activeChannels r) :=
  refreshChain (activeProb r) (activeProb_pos r root) (activeProb_sum r root) root

def channelProbability (r : Fin 3 → ℝ) (root : activeChannels r) (i : Fin 3) : ℝ :=
  if hi : i ∈ activeChannels r then
    (rateChain r root).traceKernel (visible (activeChannels r)) (observed root) (observed ⟨i,hi⟩)
  else 0

/-- The actual first-hit trace reports the physical intensity divided by
the sum of the positive intensities. The choice of initial label cancels. -/
theorem channelProbability_eq (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (root : activeChannels r) (i : Fin 3) :
    channelProbability r root i = r i / rateSum r := by
  unfold channelProbability
  split
  · unfold rateChain
    rw [trace_refresh]
    rfl
  · rename_i hi
    have hz : r i = 0 :=
      le_antisymm (le_of_not_gt (fun h => hi ((mem_activeChannels r i).mpr h))) (hr i)
    rw [hz, zero_div]

theorem diagonal_sign_not_observed (I : Interaction) (h : I.covariant) (x : Doublet)
    (root : activeChannels (I.rate x x)) :
    channelProbability (I.rate x x) root 1 = 0 := by
  rw [channelProbability_eq _ (I.rate_nonneg x x)]
  change I.sign.eval x x ^ 2 / rateSum (I.rate x x) = 0
  rw [I.sign_identical_zero h, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div]

theorem channelProbability_ratio (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (root : activeChannels r) (i j : Fin 3) :
    channelProbability r root i / channelProbability r root j = r i / r j := by
  simp only [channelProbability_eq r hr]
  field_simp [(rateSum_pos r root).ne']

/-- The mixed basis input determines the two squared coupling ratios from
measured branch probabilities. -/
theorem calibration_probabilities (I : Interaction) (h : I.covariant)
    (root : activeChannels (I.rate e₁ e₂)) :
    (channelProbability (I.rate e₁ e₂) root 0 / channelProbability (I.rate e₁ e₂) root 1 =
      ((I.couplings.1)^2/4) / (I.couplings.2.1)^2) ∧
    (channelProbability (I.rate e₁ e₂) root 2 / channelProbability (I.rate e₁ e₂) root 1 =
      (I.couplings.2.2)^2 / (I.couplings.2.1)^2) := by
  constructor <;>
    rw [channelProbability_ratio _ (I.rate_nonneg e₁ e₂), I.calibration_rates h] <;> rfl

/-- Reflection parity determines the shape of the sign channel, but these
intensities do not determine the sign of its real coupling. -/
theorem opposite_sign_same_rates (a s d : ℝ) (x y : Doublet) :
    (Interaction.ofCouplings (a,s,d)).rate x y =
      (Interaction.ofCouplings (a,-s,d)).rate x y := by
  unfold Interaction.rate
  rw [Interaction.eval_eq_channelScaling _ (Interaction.ofCouplings_covariant _),
    Interaction.eval_eq_channelScaling _ (Interaction.ofCouplings_covariant _)]
  simp [Interaction.ofCouplings_couplings, intensities, channelScaling, neg_mul]

theorem opposite_sign_distinct_interactions (a s d : ℝ) (hs : s ≠ 0) :
    Interaction.ofCouplings (a,s,d) ≠ Interaction.ofCouplings (a,-s,d) := by
  intro h
  have he := congrArg (fun I : Interaction => I.couplings.2.1) h
  simp only [Interaction.ofCouplings_couplings] at he
  exact hs (by linarith)

theorem opposite_sign_same_trace (a s d : ℝ) (x y : Doublet)
    (root₁ : activeChannels ((Interaction.ofCouplings (a,s,d)).rate x y))
    (root₂ : activeChannels ((Interaction.ofCouplings (a,-s,d)).rate x y)) (i : Fin 3) :
    channelProbability ((Interaction.ofCouplings (a,s,d)).rate x y) root₁ i =
      channelProbability ((Interaction.ofCouplings (a,-s,d)).rate x y) root₂ i := by
  rw [channelProbability_eq _ ((Interaction.ofCouplings (a,s,d)).rate_nonneg x y),
    channelProbability_eq _ ((Interaction.ofCouplings (a,-s,d)).rate_nonneg x y),
    opposite_sign_same_rates]

end
end MarkovScattering.InteractionSymmetry
