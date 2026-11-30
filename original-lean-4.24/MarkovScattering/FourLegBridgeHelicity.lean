import MarkovScattering.FourLegBridge
import MarkovScattering.MollerHelicity

/-! # Labeled trace observables for the massless helicity table -/

namespace MarkovScattering.FourLegBridge

open MollerSpinors MollerHelicity
open WordChain FiniteReturn
open scoped BigOperators

noncomputable section

/-- The first erase-rate ratio probes the ordered channel ratio, even though
the empty-state return does not distinguish the channel order. -/
def eraseRatio (P : MollerChain.State → MollerChain.State → ℝ) : ℝ :=
  P .word1 .empty / P .word2 .empty

theorem eraseRatio_Q {y₁ y₂ : ℝ} (h : y₁ + y₂ ≠ 0) :
    eraseRatio (MollerChain.Q y₁ y₂) = y₁ / y₂ := by
  unfold eraseRatio MollerChain.Q
  exact div_div_div_cancel_right₀ (mul_ne_zero (by norm_num) h) _ _

theorem inverse_eraseRatio_Q {y₁ y₂ : ℝ} (h : y₁ + y₂ ≠ 0) :
    (eraseRatio (MollerChain.Q y₁ y₂))⁻¹ = y₂ / y₁ := by
  rw [eraseRatio_Q h, inv_div]

theorem eraseRatio_trace (D : Finset (Fin 2) → ℝ) {y₁ y₂ : ℝ}
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂)
    (hp : WordChain.PositiveSlacks D (y₁ + y₂))
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ y₁ + y₂) :
    eraseRatio (fun a b => (wordModel (by decide) D (y₁ + y₂) hp hu).traceKernel _
      (traceStateEquiv a) (traceStateEquiv b)) = y₁ / y₂ := by
  have heq : (fun a b => (wordModel (by decide) D (y₁ + y₂) hp hu).traceKernel _
      (traceStateEquiv a) (traceStateEquiv b)) = MollerChain.Q y₁ y₂ := by
    funext a b
    exact wordModel_trace_eq D y₁ y₂ h₁ h₂ hp hu a b
  rw [heq, eraseRatio_Q hp.1.ne']

private theorem spinRates_pos {l₁ l₃ l₄ : Spinor} (ht : mandT l₁ l₃ ≠ 0)
    (hu : mandU l₁ l₄ ≠ 0) :
    0 < -tPhys l₁ l₃ ∧ 0 < -uPhys l₁ l₄ := by
  have ht' := lt_of_le_of_ne (mandT_nonpos (l₁ := l₁) (l₃ := l₃)) ht
  have hu' := lt_of_le_of_ne (mandU_nonpos (l₁ := l₁) (l₄ := l₄)) hu
  constructor
  · unfold tPhys
    linarith
  · unfold uPhys
    linarith

/-- The equal and the two mixed helicity norms are computed from the actual
word trace. The current and its chirality selection remain supplied physics. -/
theorem helicity_trace_readouts {l₁ l₂ l₃ l₄ : Spinor} (h : Conserved l₁ l₂ l₃ l₄)
    (ht : mandT l₁ l₃ ≠ 0) (hu : mandU l₁ l₄ ≠ 0)
    (D : Finset (Fin 2) → ℝ) (h₁ : D {0} = -tPhys l₁ l₃) (h₂ : D {1} = -uPhys l₁ l₄)
    (hp : WordChain.PositiveSlacks D (-tPhys l₁ l₃ + -uPhys l₁ l₄))
    (hb : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ -tPhys l₁ l₃ + -uPhys l₁ l₄)
    (h₁' h₂' h₃' h₄' : Bool) :
    let C := -tPhys l₁ l₃ + -uPhys l₁ l₄
    let M := wordModel (by decide) D C hp hb
    let P := fun a b => M.traceKernel _ (traceStateEquiv a) (traceStateEquiv b)
    let A := MollerHelicity.amp (tPhys l₁ l₃) (uPhys l₁ l₄)
      h₁' h₂' h₃' h₄' l₁ l₂ l₃ l₄
    (h₂' = h₁' → h₃' = h₁' → h₄' = h₁' →
      ‖A‖ = 2 * (wordTraceReturn (by decide) D C hp hb - 1)) ∧
    (h₃' = h₁' → h₄' = h₂' → h₁' ≠ h₂' → ‖A‖ = 2 * (eraseRatio P)⁻¹) ∧
    (h₄' = h₁' → h₃' = h₂' → h₁' ≠ h₂' → ‖A‖ = 2 * eraseRatio P) ∧
    (¬(h₃' = h₁' ∧ h₄' = h₂') → ¬(h₄' = h₁' ∧ h₃' = h₂') → A = 0) := by
  dsimp only
  have hpos := spinRates_pos ht hu
  have hR := wordTraceReturn_eq_moller D h₁ h₂ (mul_pos hpos.1 hpos.2) hp hb
  have hr := eraseRatio_trace D h₁ h₂ hp hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h2 h3 h4
    rw [norm_amp_equal h ht hu h2 h3 h4, hR, MollerChain.T_sub_one _ _ (mul_pos hpos.1 hpos.2)]
    rfl
  · intro h3 h4 h12
    rw [norm_amp_word_one h h3 h4 h12, hr, inv_div]
    rfl
  · intro h4 h3 h12
    rw [norm_amp_word_two h h4 h3 h12, hr]
    rfl
  · exact amp_eq_zero

private theorem spinorPhysicalSum {l₁ l₂ l₃ l₄ : Spinor} (h : Conserved l₁ l₂ l₃ l₄) :
    sPhys l₁ l₂ + tPhys l₁ l₃ + uPhys l₁ l₄ = 0 := by
  linarith only [sPhys_eq h]

/-- The physical word model takes one quarter of the spinor invariant used
before converting the spinors' four-vectors to physical momenta. -/
def spinorTraceKernel {l₁ l₂ l₃ l₄ : Spinor} (h : Conserved l₁ l₂ l₃ l₄)
    (ht : mandT l₁ l₃ ≠ 0) (hu : mandU l₁ l₄ ≠ 0) :
    MollerChain.State → MollerChain.State → ℝ :=
  physicalTraceKernel (sPhys l₁ l₂) (tPhys l₁ l₃) (uPhys l₁ l₄) (spinorPhysicalSum h)
    (neg_pos.mp (spinRates_pos ht hu).1) (neg_pos.mp (spinRates_pos ht hu).2)

def spinorTraceReturn {l₁ l₂ l₃ l₄ : Spinor} (h : Conserved l₁ l₂ l₃ l₄)
    (ht : mandT l₁ l₃ ≠ 0) (hu : mandU l₁ l₄ ≠ 0) : ℝ :=
  physicalTraceReturn (sPhys l₁ l₂) (tPhys l₁ l₃) (uPhys l₁ l₄) (spinorPhysicalSum h)
    (neg_pos.mp (spinRates_pos ht hu).1) (neg_pos.mp (spinRates_pos ht hu).2)

/-- The actual trace rates are the squared spinor pairings, with the factor
of four absorbed in the physical invariant normalization. -/
theorem spinorTraceKernel_eq_pairingWeights {l₁ l₂ l₃ l₄ : Spinor}
    (h : Conserved l₁ l₂ l₃ l₄) (ht : mandT l₁ l₃ ≠ 0) (hu : mandU l₁ l₄ ≠ 0) :
    spinorTraceKernel h ht hu =
      MollerChain.Q (Complex.normSq (eps l₁ l₃)) (Complex.normSq (eps l₁ l₄)) := by
  unfold spinorTraceKernel
  rw [physicalTraceKernel_eq]
  have h₁ : -tPhys l₁ l₃ = Complex.normSq (eps l₁ l₃) := by
    unfold tPhys
    linarith only [neg_mandT_eq (l₁ := l₁) (l₃ := l₃)]
  have h₂ : -uPhys l₁ l₄ = Complex.normSq (eps l₁ l₄) := by
    unfold uPhys
    linarith only [neg_mandU_eq (l₁ := l₁) (l₄ := l₄)]
  rw [h₁, h₂]

/-- The complete massless helicity table for the supplied spinor current,
evaluated against the actual four-leg word trace in the physical chart. -/
theorem spinor_physical_helicity {l₁ l₂ l₃ l₄ : Spinor} (h : Conserved l₁ l₂ l₃ l₄)
    (ht : mandT l₁ l₃ ≠ 0) (hu : mandU l₁ l₄ ≠ 0) (a b c d : Bool) :
    let A := MollerHelicity.amp (tPhys l₁ l₃) (uPhys l₁ l₄) a b c d l₁ l₂ l₃ l₄
    let R := spinorTraceReturn h ht hu - 1
    let r := eraseRatio (spinorTraceKernel h ht hu)
    (b = a → c = a → d = a → ‖A‖ = 2 * R) ∧
    (c = a → d = b → a ≠ b → ‖A‖ = 2 * r⁻¹) ∧
    (d = a → c = b → a ≠ b → ‖A‖ = 2 * r) ∧
    (¬(c = a ∧ d = b) → ¬(d = a ∧ c = b) → A = 0) := by
  dsimp only
  have hpos := spinRates_pos ht hu
  have hr : eraseRatio (spinorTraceKernel h ht hu) = (-tPhys l₁ l₃) / (-uPhys l₁ l₄) := by
    unfold spinorTraceKernel
    rw [physicalTraceKernel_eq, eraseRatio_Q (add_pos hpos.1 hpos.2).ne']
  refine ⟨?_, ?_, ?_, amp_eq_zero⟩
  · intro hb hc hd
    rw [norm_amp_equal h ht hu hb hc hd]
    unfold spinorTraceReturn
    rw [physicalTraceReturn_sub_one,
      MollerObservables.returnOdds_eq (spinorPhysicalSum h) (neg_pos.mp hpos.1) (neg_pos.mp hpos.2)]
  · intro hc hd hab
    rw [norm_amp_word_one h hc hd hab, hr, inv_div]
    rfl
  · intro hd hc hab
    rw [norm_amp_word_two h hd hc hab, hr]
    rfl

private def traceHelicityNorm (R r : ℝ) (a b c d : Bool) : ℝ :=
  if b = a ∧ c = a ∧ d = a then 2 * R
  else if c = a ∧ d = b then 2 * r⁻¹
  else if d = a ∧ c = b then 2 * r
  else 0

private theorem traceHelicityNorm_eq {l₁ l₂ l₃ l₄ : Spinor} (h : Conserved l₁ l₂ l₃ l₄)
    (ht : mandT l₁ l₃ ≠ 0) (hu : mandU l₁ l₄ ≠ 0) (a b c d : Bool) :
    ‖MollerHelicity.amp (tPhys l₁ l₃) (uPhys l₁ l₄) a b c d l₁ l₂ l₃ l₄‖ =
      traceHelicityNorm (spinorTraceReturn h ht hu - 1)
        (eraseRatio (spinorTraceKernel h ht hu)) a b c d := by
  have hh := spinor_physical_helicity h ht hu a b c d
  dsimp only at hh
  cases a <;> cases b <;> cases c <;> cases d
  all_goals first
    | rw [hh.1 rfl rfl rfl] <;> rfl
    | rw [hh.2.1 rfl rfl (by decide)] <;> rfl
    | rw [hh.2.2.1 rfl rfl (by decide)] <;> rfl
    | rw [hh.2.2.2 (by decide) (by decide), norm_zero]; rfl

/-- Averaging the sixteen actual spinor-current squared magnitudes over
the two incoming helicities gives the physical spin sum from the trace. -/
theorem spinor_physical_spin_average {l₁ l₂ l₃ l₄ : Spinor} (h : Conserved l₁ l₂ l₃ l₄)
    (ht : mandT l₁ l₃ ≠ 0) (hu : mandU l₁ l₄ ≠ 0) :
    let R := spinorTraceReturn h ht hu - 1
    let r := eraseRatio (spinorTraceKernel h ht hu)
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
      ‖MollerHelicity.amp (tPhys l₁ l₃) (uPhys l₁ l₄) a b c d l₁ l₂ l₃ l₄‖ ^ 2) / 4 =
      2 * (R ^ 2 + r ^ 2 + (r⁻¹) ^ 2) := by
  dsimp only
  simp_rw [traceHelicityNorm_eq h ht hu, Fintype.sum_bool]
  simp [traceHelicityNorm]
  ring

/-- On positive rates the labeled kernel identifies exactly the projective
channel ratio. An overall scale cannot be recovered. -/
theorem kernel_eq_iff_ratio {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    MollerChain.Q a b = MollerChain.Q c d ↔ a / b = c / d := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hcd : c + d ≠ 0 := (add_pos hc hd).ne'
  constructor
  · intro h
    rw [← eraseRatio_Q hab, ← eraseRatio_Q hcd, h]
  · intro h
    have hcross := (div_eq_div_iff hb.ne' hd.ne').mp h
    have hfirst : a / (2 * (a + b)) = c / (2 * (c + d)) := by
      field_simp [hab, hcd]
      linear_combination hcross
    have hsecond : b / (2 * (a + b)) = d / (2 * (c + d)) := by
      field_simp [hab, hcd]
      linear_combination -hcross
    funext x y
    cases x <;> cases y <;> simp only [MollerChain.Q, hfirst, hsecond]

/-- The scalar return loses the orientation of the ratio, even while the word
labels preserve it. -/
theorem return_ratio_fibre {r r' : ℝ} (h : 0 < r) (h' : 0 < r') :
    r + 2 + 1 / r = r' + 2 + 1 / r' ↔ r = r' ∨ r * r' = 1 := by
  constructor
  · intro he
    field_simp [h.ne', h'.ne'] at he
    have hf : (r - r') * (r * r' - 1) = 0 := by
      linear_combination he
    simpa only [mul_eq_zero, sub_eq_zero] using hf
  · rintro (rfl | he)
    · rfl
    · field_simp [h.ne', h'.ne']
      linear_combination (r - r') * he

/-- Two closed scalar return measurements agree while the labeled mixed-class
readouts separate the channel choices. -/
theorem swapped_channels_same_return_different_readout :
    MollerChain.T 1 2 = MollerChain.T 2 1 ∧
      eraseRatio (MollerChain.Q 1 2) ≠ eraseRatio (MollerChain.Q 2 1) := by
  constructor
  · norm_num [MollerChain.T]
  · rw [eraseRatio_Q (by norm_num), eraseRatio_Q (by norm_num)]
    norm_num

/-- A fixed positive kernel admits either algebraic exchange parity. Distinct
equal-channel norms require the choice of current sewing as additional input. -/
theorem exchange_sign_not_fixed_by_probabilities :
    (∀ x y, 0 ≤ MollerChain.Q 1 1 x y) ∧
      |MollerObservables.amp 1 1 (-1) (-1)| = 0 ∧
      |MollerObservables.amp 1 (-1) (-1) (-1)| = 2 := by
  refine ⟨(MollerChain.nonneg_iff 1 1 (by norm_num)).2 (by norm_num), ?_, ?_⟩ <;>
    norm_num [MollerObservables.amp]

end
end MarkovScattering.FourLegBridge
