import MarkovScattering.FourLegBridge
import MarkovScattering.ScalarBubble

/-! # The two-edge graph cut in four-leg coordinates -/

namespace MarkovScattering.FourLegBridge

open WordChain FiniteReturn
open scoped BigOperators

noncomputable section

/-- An injected real energy subtracts from one singleton cut and adds to the other. -/
def injectedCut (a b ξ : ℝ) (S : Finset (Fin 2)) : ℝ :=
  (ScalarBubble.network a b).cut S +
    ξ * ((if 1 ∈ S then 1 else 0) - (if 0 ∈ S then 1 else 0))

theorem bubble_scale_eq (a b : ℝ) : (ScalarBubble.network a b).scale = 2 * (a + b) := by
  simp [EdgeJobs.Network.scale, ScalarBubble.network]

theorem injectedCut_singletons (a b ξ : ℝ) :
    injectedCut a b ξ {0} = a + b - ξ ∧ injectedCut a b ξ {1} = a + b + ξ := by
  constructor <;>
    norm_num [injectedCut, ScalarBubble.network, EdgeJobs.Network.cut, EdgeJobs.Network.crossing,
      Fintype.sum_bool]
  all_goals ring

theorem injectedCut_univ (a b ξ : ℝ) : injectedCut a b ξ Finset.univ = 0 := by
  simp [injectedCut]

theorem bubble_kernel_eq (a b ξ : ℝ) (x y : MollerChain.State) :
    WordChain.kernel (injectedCut a b ξ) (ScalarBubble.network a b).scale (word x) (word y) =
      MollerChain.Q (a + b - ξ) (a + b + ξ) x y := by
  rw [bubble_scale_eq, show 2 * (a + b) = (a + b - ξ) + (a + b + ξ) by ring]
  exact kernel_eq _ _ _ (injectedCut_singletons a b ξ).1 (injectedCut_singletons a b ξ).2 x y

/-- This condition includes boundary kernels with an absorbing word. -/
theorem bubble_stochastic_iff (a b ξ : ℝ) (hΩ : 0 < a + b) :
    (∀ x y, 0 ≤ WordChain.kernel (injectedCut a b ξ) (ScalarBubble.network a b).scale x y) ↔
      |ξ| ≤ a + b := by
  have hsum : (a + b - ξ) + (a + b + ξ) ≠ 0 := by linarith
  have heq :
      (∀ x y, 0 ≤ WordChain.kernel (injectedCut a b ξ) (ScalarBubble.network a b).scale x y) ↔
      ∀ x y, 0 ≤ MollerChain.Q (a + b - ξ) (a + b + ξ) x y := by
    constructor
    · intro h x y
      rw [← bubble_kernel_eq]
      exact h (word x) (word y)
    · intro h x y
      rw [← stateEquiv.apply_symm_apply x, ← stateEquiv.apply_symm_apply y]
      exact (bubble_kernel_eq a b ξ _ _).symm ▸ h _ _
  rw [heq, MollerChain.nonneg_iff _ _ hsum, abs_le]
  constructor
  · intro hp
    constructor
    · by_contra! hn
      have h := mul_neg_of_pos_of_neg (show 0 < a + b - ξ by linarith)
        (show a + b + ξ < 0 by linarith)
      linarith
    · by_contra! hn
      have h := mul_neg_of_neg_of_pos (show a + b - ξ < 0 by linarith)
        (show 0 < a + b + ξ by linarith)
      linarith
  · rintro ⟨hl, hr⟩
    exact mul_nonneg (by linarith) (by linarith)

private theorem singleton_of_proper {S : Finset (Fin 2)} (hs : S.Nonempty)
    (hne : S ≠ Finset.univ) : ∃ i, S = {i} := by
  apply Finset.card_eq_one.mp
  have hp := Finset.card_pos.mpr hs
  have hc := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem injectedCut_positive (a b ξ : ℝ) (h : |ξ| < a + b) :
    WordChain.PositiveSlacks (injectedCut a b ξ) (ScalarBubble.network a b).scale := by
  have hh := abs_lt.mp h
  refine ⟨by rw [bubble_scale_eq]; linarith only [hh.1, hh.2], ?_⟩
  intro S hS hne
  obtain ⟨i, rfl⟩ := singleton_of_proper hS hne
  fin_cases i
  · change 0 < injectedCut a b ξ {0}
    rw [(injectedCut_singletons a b ξ).1]; linarith only [hh.2]
  · change 0 < injectedCut a b ξ {1}
    rw [(injectedCut_singletons a b ξ).2]; linarith only [hh.1]

theorem injectedCut_upper (a b ξ : ℝ) (h : |ξ| < a + b) :
    ∀ S, S.Nonempty → S ≠ Finset.univ → injectedCut a b ξ S ≤ (ScalarBubble.network a b).scale := by
  intro S hS hne
  obtain ⟨i, rfl⟩ := singleton_of_proper hS hne
  have hh := abs_lt.mp h
  rw [bubble_scale_eq]
  fin_cases i
  · change injectedCut a b ξ {0} ≤ 2 * (a + b)
    rw [(injectedCut_singletons a b ξ).1]; linarith only [hh.1]
  · change injectedCut a b ξ {1} ≤ 2 * (a + b)
    rw [(injectedCut_singletons a b ξ).2]; linarith only [hh.2]

theorem bubble_trace_eq (a b ξ : ℝ) (h : |ξ| < a + b) (x y : MollerChain.State) :
    (wordModel (by decide) (injectedCut a b ξ) (ScalarBubble.network a b).scale
      (injectedCut_positive a b ξ h) (injectedCut_upper a b ξ h)).traceKernel _
        (traceStateEquiv x) (traceStateEquiv y) = MollerChain.Q (a+b-ξ) (a+b+ξ) x y := by
  rw [traceKernel_eq_kernel]
  exact bubble_kernel_eq a b ξ x y

/-- Below threshold the normalized true return is the real injected-energy
cut readout, with both denominators carrying the same positive chart scale. -/
theorem bubble_readout (a b ξ : ℝ) (h : |ξ| < a + b) :
    (wordTraceReturn (by decide) (injectedCut a b ξ) (ScalarBubble.network a b).scale
      (injectedCut_positive a b ξ h) (injectedCut_upper a b ξ h) - 1) /
        (ScalarBubble.network a b).scale = 2 * (a + b) / ((a + b) ^ 2 - ξ ^ 2) := by
  have hcut := injectedCut_singletons a b ξ
  have hab := abs_lt.mp h
  have hleft : 0 < a + b - ξ := by linarith only [hab.2]
  have hright : 0 < a + b + ξ := by linarith only [hab.1]
  have hprod := mul_pos hleft hright
  have hs : (ScalarBubble.network a b).scale = (a + b - ξ) + (a + b + ξ) := by
    rw [bubble_scale_eq]; ring
  have hread (C : ℝ) (he : C = (a + b - ξ) + (a + b + ξ))
      (hp : WordChain.PositiveSlacks (injectedCut a b ξ) C)
      (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → injectedCut a b ξ S ≤ C) :
      (wordTraceReturn (by decide) (injectedCut a b ξ) C hp hu - 1) / C =
        2 * (a + b) / ((a + b) ^ 2 - ξ ^ 2) := by
    subst C
    rw [wordTraceReturn_eq_moller _ hcut.1 hcut.2 hprod hp hu,
      MollerChain.T_sub_one _ _ hprod,
      mul_div_cancel_left₀ _ (add_pos hleft hright).ne',
      show (a + b) ^ 2 - ξ ^ 2 = (a + b - ξ) * (a + b + ξ) by ring]
    field_simp [hleft.ne', hright.ne']
    ring
  exact hread _ hs _ _

theorem bubble_boundary_absorbs (a b : ℝ) :
    WordChain.kernel (injectedCut a b (a+b)) (ScalarBubble.network a b).scale
        (word .word1) (word .word1) = 1 ∧
      WordChain.kernel (injectedCut a b (-(a+b))) (ScalarBubble.network a b).scale
        (word .word2) (word .word2) = 1 := by
  constructor
  · rw [bubble_kernel_eq]
    simp only [MollerChain.Q, sub_self, zero_div, sub_zero]
  · rw [bubble_kernel_eq]
    simp only [MollerChain.Q, add_neg_cancel, zero_div, sub_zero]

/-- The common sign is invisible to probabilities, but visible to the dimensional normalization. -/
theorem signed_channels (y₁ y₂ : ℝ) :
    MollerChain.Q (-y₁) (-y₂) = MollerChain.Q y₁ y₂ ∧
    (MollerChain.T (-y₁) (-y₂) - 1) / ((-y₁) + (-y₂)) =
      -((MollerChain.T y₁ y₂ - 1) / (y₁ + y₂)) := by
  have hs : (-y₁) + (-y₂) = -(y₁ + y₂) := by ring
  constructor
  · funext x y
    cases x <;> cases y <;>
      simp only [MollerChain.Q, hs, mul_neg, neg_div_neg_eq]
  · simp only [MollerChain.T, hs, neg_sq, neg_mul_neg, div_neg]

end
end MarkovScattering.FourLegBridge
