import MarkovScattering.FourLegBridge

/-! # The free-scale four-leg chain and its distinction from the affine slice -/

namespace MarkovScattering.FourLegBridge

open WordChain WordGeometry FiniteReturn
open scoped BigOperators

noncomputable section

theorem freeScale_stochastic_iff (D : Finset (Fin 2) → ℝ) (y₁ y₂ C : ℝ)
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (hC : 0 < C) :
    (∀ x y, 0 ≤ WordChain.kernel D C x y) ↔
      (0 ≤ y₁ ∧ y₁ ≤ 2 * C) ∧ (0 ≤ y₂ ∧ y₂ ≤ 2 * C) := by
  rw [← HeavyExchange.QC_nonneg_iff y₁ y₂ C hC]
  constructor
  · intro h x y
    rw [← kernel_eq_freeScale D y₁ y₂ C h₁ h₂]
    exact h (word x) (word y)
  · intro h x y
    rw [← stateEquiv.apply_symm_apply x, ← stateEquiv.apply_symm_apply y]
    exact (kernel_eq_freeScale D y₁ y₂ C h₁ h₂ _ _).symm ▸ h _ _

/-- The two-leaf host is stochastic throughout the exact holding-probability
chamber, including positive slacks greater than C. -/
def freeScaleModel (D : Finset (Fin 2) → ℝ) (y₁ y₂ C : ℝ)
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (hp : WordChain.PositiveSlacks D C)
    (h₁' : 0 ≤ y₁ ∧ y₁ ≤ 2 * C) (h₂' : 0 ≤ y₂ ∧ y₂ ≤ 2 * C) :
    RootedChain (WordChain.State 2) where
  P := WordChain.kernel D C
  mass := WordChain.mass D C
  root := WordChain.root (by decide)
  nonneg := (freeScale_stochastic_iff D y₁ y₂ C h₁ h₂ hp.1).mpr ⟨h₁', h₂'⟩
  rowSum := WordChain.kernel_sum D C
  positive := WordChain.mass_pos D C hp
  stationary := WordChain.mass_stationary D C hp.1.ne' (fun S hS hs => (hp.2 S hS hs).ne')
  toRoot := WordChain.reaches_root D C hp (by decide)

theorem freeScale_trace_eq (D : Finset (Fin 2) → ℝ) (y₁ y₂ C : ℝ)
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (hp : WordChain.PositiveSlacks D C)
    (h₁' : 0 ≤ y₁ ∧ y₁ ≤ 2 * C) (h₂' : 0 ≤ y₂ ∧ y₂ ≤ 2 * C) (a b : MollerChain.State) :
    (freeScaleModel D y₁ y₂ C h₁ h₂ hp h₁' h₂').traceKernel _
      (traceStateEquiv a) (traceStateEquiv b) = HeavyExchange.QC y₁ y₂ C a b := by
  rw [traceKernel_eq_kernel]
  exact kernel_eq_freeScale D y₁ y₂ C h₁ h₂ a b

/-- Heavy mass shifts at fixed scale s fail the unshifted planar closure
condition, even in kinematics where the free-scale host is stochastic. -/
theorem heavy_no_unshifted_affine_slice (s t u M2 : ℝ) (hstu : s + t + u = 0)
    (hM : 0 < M2) :
    ¬ ∃ (c : Finset (Fin 2) → ℝ) (y : Fin 2 → ℝ), scale c = s ∧ y ∈ slice c ∧
      slack c y {0} = M2 - t ∧ slack c y {1} = M2 - u := by
  rintro ⟨c, y, hs, hy, h₁, h₂⟩
  change (∑ i, y i) = scale c at hy
  rw [Fin.sum_univ_two, hs] at hy
  simp only [slack_singleton] at h₁ h₂
  linarith only [hstu, hM, h₁, h₂, hy]

end
end MarkovScattering.FourLegBridge
