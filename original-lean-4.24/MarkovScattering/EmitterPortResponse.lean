import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The external response of a single reversible three-outcome vertex. The two
external ports stand for the two persistent material labels on the photon line.
The emitter port returns its outgoing amplitude after multiplying by a unit
phase. Port flux is squared complex amplitude. -/

open scoped BigOperators

namespace MarkovScattering.EmitterPortResponse

structure Weights where
  p0 : ℝ
  p1 : ℝ
  r : ℝ
  p0_pos : 0 < p0
  p1_pos : 0 < p1
  r_pos : 0 < r
  total : p0 + p1 + r = 1

namespace Weights

noncomputable section

variable (P : Weights)

/-- Ports 0 and 1 are external. Port 2 belongs to the emitter. -/
def weight : Fin 3 → ℝ := ![P.p0, P.p1, P.r]

/-- The local Markov observation chooses a port with the same probabilities
on every arrival. Its stationary law is the port row itself. -/
def transition (_ : Fin 3) (j : Fin 3) : ℝ := P.weight j

theorem transition_nonneg (i j : Fin 3) : 0 ≤ P.transition i j := by
  fin_cases j
  · exact P.p0_pos.le
  · exact P.p1_pos.le
  · exact P.r_pos.le

theorem transition_row_sum (i : Fin 3) : ∑ j, P.transition i j = 1 := by
  rw [Fin.sum_univ_three]
  exact P.total

theorem transition_detailed_balance (i j : Fin 3) :
    P.weight i * P.transition i j = P.weight j * P.transition j i :=
  mul_comm _ _

def root (j : Fin 3) : ℝ := Real.sqrt (P.weight j)

theorem root_sq (j : Fin 3) : P.root j ^ 2 = P.weight j :=
  Real.sq_sqrt (P.transition_nonneg 0 j)

def projection (u : Fin 3 → ℂ) : ℂ := ∑ j, (P.root j : ℂ) * u j

/-- The Grover/Szegedy reflection of the normalized square-root row. -/
def reflection (u : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  -u j + 2 * (P.root j : ℂ) * P.projection u

def externalProjection (x : Fin 2 → ℂ) : ℂ :=
  (P.root 0 : ℂ) * x 0 + (P.root 1 : ℂ) * x 1

def attach (x : Fin 2 → ℂ) (z : ℂ) : Fin 3 → ℂ := Fin.lastCases z x

private theorem projection_attach (x : Fin 2 → ℂ) (z : ℂ) :
    P.projection (attach x z) = P.externalProjection x + (P.root 2 : ℂ) * z := by
  rw [projection, Fin.sum_univ_three]
  rfl

def loopReflectivity : ℝ := 2 * P.r - 1

def denominator (t : ℂ) : ℂ := 1 - (P.loopReflectivity : ℂ) * t

theorem denominator_ne_zero {t : ℂ} (ht : Complex.normSq t = 1) :
    P.denominator t ≠ 0 := by
  intro hd
  have h := congrArg Complex.normSq (sub_eq_zero.mp hd)
  rw [Complex.normSq_one, Complex.normSq_mul, Complex.normSq_ofReal, ht, mul_one] at h
  have hp : 0 < 1 - P.loopReflectivity := by
    unfold loopReflectivity
    linarith [P.total, P.p0_pos, P.p1_pos]
  have hm : 0 < 1 + P.loopReflectivity := by
    unfold loopReflectivity
    linarith [P.r_pos]
  have hf := mul_pos hp hm
  nlinarith only [h, hf]

private theorem reflection_internal (x : Fin 2 → ℂ) (z : ℂ) :
    P.reflection (attach x z) 2 =
      2 * (P.root 2 : ℂ) * P.externalProjection x + (P.loopReflectivity : ℂ) * z := by
  have hs : (P.root 2 : ℂ) ^ 2 = (P.r : ℂ) := by
    exact_mod_cast P.root_sq 2
  rw [reflection, P.projection_attach]
  change -z + _ = _
  simp only [loopReflectivity, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  linear_combination 2 * z * hs

/-- The loop output is fixed by the reflection and the one-tick feedback. -/
def loopOutput (t : ℂ) (x : Fin 2 → ℂ) : ℂ :=
  2 * (P.root 2 : ℂ) * P.externalProjection x / P.denominator t

theorem loop_fixed_iff {t : ℂ} (ht : Complex.normSq t = 1) (x : Fin 2 → ℂ) (y : ℂ) :
    P.reflection (attach x (t * y)) 2 = y ↔ y = P.loopOutput t x := by
  rw [P.reflection_internal, loopOutput, eq_div_iff (P.denominator_ne_zero ht)]
  unfold denominator
  constructor <;> intro h <;> linear_combination -h

def rankOneFactor (t : ℂ) : ℂ := 2 * (1 + t) / P.denominator t

def externalOutput (t : ℂ) (x : Fin 2 → ℂ) (i : Fin 2) : ℂ :=
  -x i + P.rankOneFactor t * (P.root i.castSucc : ℂ) * P.externalProjection x

/-- Eliminating the loop yields the external rank-one response. -/
theorem reflection_external {t : ℂ} (ht : Complex.normSq t = 1) (x : Fin 2 → ℂ) (i : Fin 2) :
    P.reflection (attach x (t * P.loopOutput t x)) i.castSucc = P.externalOutput t x i := by
  have hs : (P.root 2 : ℂ) ^ 2 = (P.r : ℂ) := by
    exact_mod_cast P.root_sq 2
  rw [reflection, P.projection_attach]
  simp only [attach, Fin.lastCases_castSucc, externalOutput, loopOutput, rankOneFactor]
  field_simp [P.denominator_ne_zero ht]
  simp only [denominator, loopReflectivity, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  linear_combination 4 * t * (P.root i.castSucc : ℂ) * P.externalProjection x * hs

/-- The reflected amplitudes and the feedback equation have a unique solution
for any pair of external inputs. -/
theorem feedback_solution_iff {t : ℂ} (ht : Complex.normSq t = 1) (x v : Fin 2 → ℂ) (y : ℂ) :
    P.reflection (attach x (t * y)) = attach v y ↔
      y = P.loopOutput t x ∧ v = P.externalOutput t x := by
  constructor
  · intro h
    have hy := (P.loop_fixed_iff ht x y).1 (congrFun h 2)
    refine ⟨hy, funext (fun i => ?_)⟩
    calc
      v i = P.reflection (attach x (t * y)) i.castSucc := by
        simpa only [attach, Fin.lastCases_castSucc] using (congrFun h i.castSucc).symm
      _ = P.externalOutput t x i := hy ▸ P.reflection_external ht x i
  · rintro ⟨rfl, rfl⟩
    funext j
    induction j using Fin.lastCases with
    | last => exact (P.loop_fixed_iff ht x _).2 rfl
    | cast i =>
      simpa only [attach, Fin.lastCases_castSucc] using P.reflection_external ht x i

/-- The external scattering matrix in the material-label basis. -/
def scatteringMatrix (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => -(if i = j then 1 else 0) +
    P.rankOneFactor t * (P.root i.castSucc : ℂ) * (P.root j.castSucc : ℂ)

theorem externalOutput_eq_matrix (t : ℂ) (x : Fin 2 → ℂ) (i : Fin 2) :
    P.externalOutput t x i = ∑ j, P.scatteringMatrix t i j * x j := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [externalOutput, scatteringMatrix, externalProjection] <;> ring

def basisInput (j i : Fin 2) : ℂ := if i = j then 1 else 0

theorem externalOutput_basis (t : ℂ) (i j : Fin 2) :
    P.externalOutput t (basisInput j) i = P.scatteringMatrix t i j := by
  rw [P.externalOutput_eq_matrix, Fin.sum_univ_two]
  fin_cases j <;> simp [basisInput]

private theorem reflection_flux (u : Fin 3 → ℂ) :
    (∑ j, Complex.normSq (P.reflection u j)) = ∑ j, Complex.normSq (u j) := by
  have h : P.root 0 ^ 2 + P.root 1 ^ 2 + P.root 2 ^ 2 = 1 := by
    rw [P.root_sq, P.root_sq, P.root_sq]
    exact P.total
  simp only [Fin.sum_univ_three, reflection, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul,
    sub_zero, add_zero]
  unfold projection
  simp only [Fin.sum_univ_three, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination 4 * (((P.root 0 * (u 0).re + P.root 1 * (u 1).re +
    P.root 2 * (u 2).re) ^ 2) + ((P.root 0 * (u 0).im + P.root 1 * (u 1).im +
    P.root 2 * (u 2).im) ^ 2)) * h

/-- The unit loop phase preserves its input and output flux. Removing those
equal terms from the three-port reflection leaves external flux conservation. -/
theorem external_flux {t : ℂ} (ht : Complex.normSq t = 1) (x : Fin 2 → ℂ) :
    (∑ i, Complex.normSq (P.externalOutput t x i)) = ∑ i, Complex.normSq (x i) := by
  let y := P.loopOutput t x
  have h := P.reflection_flux (attach x (t * y))
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  change Complex.normSq (P.reflection (attach x (t * y)) (Fin.castSucc (0 : Fin 2))) +
    Complex.normSq (P.reflection (attach x (t * y)) (Fin.castSucc (1 : Fin 2))) +
    Complex.normSq (P.reflection (attach x (t * y)) 2) =
      Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (t * y) at h
  rw [P.reflection_external ht, P.reflection_external ht, (P.loop_fixed_iff ht x y).2 rfl,
    Complex.normSq_mul, ht, one_mul] at h
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_right_cancel h

/-- Probability of leaving in material label 1 for unit input in label 0. -/
def conversionProbability (t : ℂ) : ℝ := Complex.normSq (P.scatteringMatrix t 1 0)

theorem conversionProbability_le_one {t : ℂ} (ht : Complex.normSq t = 1) :
    P.conversionProbability t ≤ 1 := by
  have h := P.external_flux ht (basisInput 0)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [basisInput, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false,
    Complex.normSq_one, Complex.normSq_zero, add_zero] at h
  rw [P.externalOutput_basis, P.externalOutput_basis] at h
  unfold conversionProbability
  linarith [Complex.normSq_nonneg (P.scatteringMatrix t 0 0)]

theorem conversionProbability_eq (t : ℂ) :
    P.conversionProbability t =
      4 * P.p0 * P.p1 * Complex.normSq (1 + t) / Complex.normSq (P.denominator t) := by
  have h0 : P.root 0 * P.root 0 = P.p0 := by simpa [pow_two] using P.root_sq 0
  have h1 : P.root 1 * P.root 1 = P.p1 := by simpa [pow_two] using P.root_sq 1
  simp only [conversionProbability, scatteringMatrix, show (1 : Fin 2) ≠ 0 by decide,
    if_false, neg_zero, zero_add, rankOneFactor, Complex.normSq_mul, Complex.normSq_div,
    Complex.normSq_ofReal, Complex.normSq_ofNat, Fin.castSucc_one, Fin.castSucc_zero, h0, h1]
  ring

theorem conversion_at_resonance :
    P.conversionProbability 1 = 4 * P.p0 * P.p1 / (P.p0 + P.p1) ^ 2 := by
  have hd : P.denominator 1 = ((2 * (P.p0 + P.p1) : ℝ) : ℂ) := by
    unfold denominator
    rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_inj]
    unfold loopReflectivity
    linarith [P.total]
  rw [P.conversionProbability_eq, hd, Complex.normSq_ofReal]
  have hp : 0 < P.p0 + P.p1 := add_pos P.p0_pos P.p1_pos
  norm_num [show 1 + 1 = (2 : ℂ) by norm_num, Complex.normSq_ofNat]
  field_simp [hp.ne']
  ring

theorem perfect_conversion_at_resonance_iff :
    P.conversionProbability 1 = 1 ↔ P.p0 = P.p1 := by
  rw [P.conversion_at_resonance, div_eq_iff (pow_ne_zero _ (add_pos P.p0_pos P.p1_pos).ne'),
    one_mul]
  constructor
  · intro h
    have hdiff : (P.p0 - P.p1) ^ 2 = 0 := by nlinarith only [h]
    exact sub_eq_zero.mp (pow_eq_zero hdiff)
  · intro h
    rw [h]
    ring

theorem conversion_at_antiresonance : P.conversionProbability (-1) = 0 := by
  rw [P.conversionProbability_eq]
  simp

end
end Weights
end MarkovScattering.EmitterPortResponse
