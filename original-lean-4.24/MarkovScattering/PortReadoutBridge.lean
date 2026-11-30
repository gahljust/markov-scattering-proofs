import MarkovScattering.EmitterPortResponse
import MarkovScattering.PortRefinementRigidity

/-! The rule forced by refinement, expressed in flux-normalized amplitudes,
is the three-port reflection used by the one-loop emitter response. -/

open scoped BigOperators

namespace MarkovScattering.EmitterPortResponse.Weights

noncomputable section

open PortRefinementRigidity

variable (P : EmitterPortResponse.Weights)

private theorem weight_pos (i : Fin 3) : 0 < P.weight i := by
  fin_cases i
  · exact P.p0_pos
  · exact P.p1_pos
  · exact P.r_pos

/-- The emitter and its two external labels as one row in the refinement rule. -/
def portRow : Row (Fin 3) where
  weight := P.weight
  pos := P.weight_pos
  total := P.transition_row_sum 0

private theorem root_ne_zero (i : Fin 3) : (P.root i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (P.weight_pos i)).ne'

/-- Multiplying by the square root of each label's weight gives orthonormal
amplitude coordinates. -/
def toAmplitude (f : Fin 3 → ℂ) (i : Fin 3) : ℂ := (P.root i : ℂ) * f i

def toWeightedFunction (u : Fin 3 → ℂ) (i : Fin 3) : ℂ := u i / (P.root i : ℂ)

theorem normSq_toAmplitude (f : Fin 3 → ℂ) (i : Fin 3) :
    Complex.normSq (P.toAmplitude f i) = P.weight i * Complex.normSq (f i) := by
  rw [toAmplitude, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two, P.root_sq]

theorem toAmplitude_toWeightedFunction (u : Fin 3 → ℂ) :
    P.toAmplitude (P.toWeightedFunction u) = u := by
  funext i
  unfold toAmplitude toWeightedFunction
  field_simp [P.root_ne_zero i]

theorem toWeightedFunction_toAmplitude (f : Fin 3 → ℂ) :
    P.toWeightedFunction (P.toAmplitude f) = f := by
  funext i
  unfold toAmplitude toWeightedFunction
  field_simp [P.root_ne_zero i]

private theorem mean_toWeightedFunction (u : Fin 3 → ℂ) :
    mean P.portRow (P.toWeightedFunction u) = P.projection u := by
  unfold mean projection
  apply Finset.sum_congr rfl
  intro i _
  have hi : (P.root i : ℂ) ^ 2 = (P.weight i : ℂ) := by
    exact_mod_cast P.root_sq i
  change (P.weight i : ℂ) * (u i / (P.root i : ℂ)) = (P.root i : ℂ) * u i
  rw [← hi]
  field_simp [P.root_ne_zero i]

/-- The complex linear coin becomes the Grover/Szegedy reflection after
changing from weighted functions to orthonormal port amplitudes. -/
theorem conjugated_coin (C : Family) (u : Fin 3 → ℂ) :
    P.toAmplitude (C.coin P.portRow (P.toWeightedFunction u)) = P.reflection u := by
  funext i
  change (P.root i : ℂ) * C.coin P.portRow (P.toWeightedFunction u) i = P.reflection u i
  rw [C.coin_eq_reflection, P.mean_toWeightedFunction, mul_sub]
  have h := congrFun (P.toAmplitude_toWeightedFunction u) i
  change (P.root i : ℂ) * P.toWeightedFunction u i = u i at h
  rw [h, reflection]
  ring

/-- The forced local rule gives the same unique feedback response on the
external material labels, with the same loop output. -/
theorem conjugated_feedback_iff (C : Family) {t : ℂ} (ht : Complex.normSq t = 1)
    (x v : Fin 2 → ℂ) (y : ℂ) :
    P.toAmplitude (C.coin P.portRow (P.toWeightedFunction (attach x (t * y)))) = attach v y ↔
      y = P.loopOutput t x ∧ v = P.externalOutput t x := by
  rw [P.conjugated_coin]
  exact P.feedback_solution_iff ht x v y

/-- Signed imbalance of the two external weights conditional on an external label. -/
def labelImbalance : ℝ := 1 - 2 * P.p0 / (P.p0 + P.p1)

theorem conversion_at_resonance_eq_one_sub_sq :
    P.conversionProbability 1 = 1 - P.labelImbalance ^ 2 := by
  rw [P.conversion_at_resonance]
  unfold labelImbalance
  field_simp [(add_pos P.p0_pos P.p1_pos).ne']
  ring

theorem perfect_conversion_iff_labelImbalance_zero :
    P.conversionProbability 1 = 1 ↔ P.labelImbalance = 0 := by
  rw [P.conversion_at_resonance_eq_one_sub_sq]
  constructor
  · intro h
    exact pow_eq_zero (show P.labelImbalance ^ 2 = 0 by linarith only [h])
  · intro h
    simp [h]

end
end MarkovScattering.EmitterPortResponse.Weights
