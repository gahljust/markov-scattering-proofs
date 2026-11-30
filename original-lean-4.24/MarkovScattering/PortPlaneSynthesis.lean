import MarkovScattering.PortRefinementRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp

/-! Two strictly positive binary reflections synthesize a native plane
rotation. Repeating the same pair three times covers a full turn. -/

open scoped BigOperators

namespace MarkovScattering.PortPlaneSynthesis

noncomputable section

abbrev PlaneMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- The selected binary reflection in orthonormal amplitude coordinates. -/
def selectedReflection (p : ℝ) : PlaneMatrix :=
  !![2 * p - 1, 2 * Real.sqrt (p * (1 - p));
     2 * Real.sqrt (p * (1 - p)), 1 - 2 * p]

def swap : PlaneMatrix := !![0, 1; 1, 0]

def rotation (t : ℝ) : PlaneMatrix :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

def gateProbability (t : ℝ) : ℝ := (1 - Real.sin t) / 2

theorem selectedReflection_half : selectedReflection (1 / 2) = swap := by
  have h : Real.sqrt ((1 / 2) * (1 - 1 / 2)) = 1 / 2 := calc
    _ = Real.sqrt ((1 / 2 : ℝ) ^ 2) := by congr 1; norm_num
    _ = _ := Real.sqrt_sq (by norm_num)
  unfold selectedReflection swap
  rw [h]
  norm_num

theorem gateProbability_pos_lt_one {t : ℝ} (hL : -(Real.pi / 2) < t) (hU : t < Real.pi / 2) :
    0 < gateProbability t ∧ gateProbability t < 1 := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨hL, hU⟩
  have hn := Real.sin_sq_add_cos_sq t
  have hs : Real.sin t ^ 2 < 1 := by linarith only [hn, sq_pos_of_pos hc]
  have hs₀ : -1 < Real.sin t := lt_of_le_of_ne (Real.neg_one_le_sin t) (by
    intro h
    rw [← h] at hs
    norm_num at hs)
  have hs₁ : Real.sin t < 1 := lt_of_le_of_ne (Real.sin_le_one t) (by
    intro h
    rw [h] at hs
    norm_num at hs)
  unfold gateProbability
  exact ⟨by linarith only [hs₁], by linarith only [hs₀]⟩

private theorem offDiagonal_gateProbability {t : ℝ}
    (hL : -(Real.pi / 2) < t) (hU : t < Real.pi / 2) :
    2 * Real.sqrt (gateProbability t * (1 - gateProbability t)) = Real.cos t := by
  have hp := gateProbability_pos_lt_one hL hU
  have hcos := Real.cos_pos_of_mem_Ioo ⟨hL, hU⟩
  have hsquare : (2 * Real.sqrt (gateProbability t * (1 - gateProbability t))) ^ 2 =
      Real.cos t ^ 2 := calc
    _ = 4 * (gateProbability t * (1 - gateProbability t)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
      norm_num
    _ = 1 - Real.sin t ^ 2 := by unfold gateProbability; ring
    _ = _ := by linarith only [Real.sin_sq_add_cos_sq t]
  have hnonneg := Real.sqrt_nonneg (gateProbability t * (1 - gateProbability t))
  have hsum : 0 < 2 * Real.sqrt (gateProbability t * (1 - gateProbability t)) + Real.cos t := by
    linarith only [hnonneg, hcos]
  have hprod : (2 * Real.sqrt (gateProbability t * (1 - gateProbability t)) - Real.cos t) *
      (2 * Real.sqrt (gateProbability t * (1 - gateProbability t)) + Real.cos t) = 0 := by
    nlinarith only [hsquare]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum.ne')

private theorem selectedReflection_mul_swap (p : ℝ) :
    selectedReflection p * swap =
      !![2 * Real.sqrt (p * (1 - p)), 2 * p - 1; 1 - 2 * p, 2 * Real.sqrt (p * (1 - p))] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [selectedReflection, swap, Matrix.mul_apply, Fin.sum_univ_two]

/-- The equal split acts first, followed by the selected split. -/
theorem pair_eq_rotation {t : ℝ} (hL : -(Real.pi / 2) < t) (hU : t < Real.pi / 2) :
    selectedReflection (gateProbability t) * selectedReflection (1 / 2) = rotation t := by
  have h₀ : 2 * gateProbability t - 1 = -Real.sin t := by unfold gateProbability; ring
  have h₁ : 1 - 2 * gateProbability t = Real.sin t := by unfold gateProbability; ring
  unfold rotation
  rw [selectedReflection_half, selectedReflection_mul_swap, offDiagonal_gateProbability hL hU, h₀, h₁]

theorem rotation_mul (s t : ℝ) : rotation s * rotation t = rotation (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Every angle in the principal interval is three identical pairs of
strictly positive binary gates, with the selected split at one third angle. -/
theorem three_pairs_synthesize {t : ℝ} (hL : -Real.pi ≤ t) (hU : t ≤ Real.pi) :
    0 < gateProbability (t / 3) ∧ gateProbability (t / 3) < 1 ∧
      (selectedReflection (gateProbability (t / 3)) * selectedReflection (1 / 2)) ^ 3 =
        rotation t := by
  have hsmall₀ : -(Real.pi / 2) < t / 3 := by linarith only [hL, Real.pi_pos]
  have hsmall₁ : t / 3 < Real.pi / 2 := by linarith only [hU, Real.pi_pos]
  obtain ⟨hp₀, hp₁⟩ := gateProbability_pos_lt_one hsmall₀ hsmall₁
  refine ⟨hp₀, hp₁, ?_⟩
  rw [pair_eq_rotation hsmall₀ hsmall₁, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, pow_two, rotation_mul, rotation_mul]
  congr 1
  ring

open PortRefinementRigidity

def binaryRoot (p : ℝ) : Fin 2 → ℝ := ![Real.sqrt p, Real.sqrt (1 - p)]

/-- In orthonormal amplitude coordinates the admissible binary coin is
exactly the selected reflection used in the rotation synthesis. -/
theorem selectedReflection_eq_conjugated (F : Family) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (a : Fin 2 → ℂ) (i : Fin 2) :
    (binaryRoot p i : ℂ) *
        F.coin (binary p hp hp₁) (fun j => a j / (binaryRoot p j : ℂ)) i =
      ∑ j, (selectedReflection p i j : ℂ) * a j := by
  let B := binary p hp hp₁
  let b : Fin 2 → ℂ := fun j => a j / (binaryRoot p j : ℂ)
  have hsq (j : Fin 2) : binaryRoot p j ^ 2 = B.weight j := by
    fin_cases j
    · exact Real.sq_sqrt hp.le
    · exact Real.sq_sqrt (sub_nonneg.mpr hp₁.le)
  have hs (j : Fin 2) : (binaryRoot p j : ℂ) ^ 2 = (B.weight j : ℂ) := by
    exact_mod_cast hsq j
  have hn (j : Fin 2) : (binaryRoot p j : ℂ) ≠ 0 := by
    intro h
    have hz : (B.weight j : ℂ) = 0 := by rw [← hs j, h]; simp
    exact (Complex.ofReal_ne_zero.mpr (B.pos j).ne') hz
  have hb (j : Fin 2) : (binaryRoot p j : ℂ) * b j = a j := by
    unfold b
    field_simp [hn j]
  have hm : mean B b = ∑ j, (binaryRoot p j : ℂ) * a j := by
    unfold mean
    apply Finset.sum_congr rfl
    intro j _
    unfold b
    rw [← hs j]
    field_simp [hn j]
  have h₀ : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := hs 0
  have h₁ : (Real.sqrt (1 - p) : ℂ) ^ 2 = ((1 - p : ℝ) : ℂ) := hs 1
  change (binaryRoot p i : ℂ) * F.coin B b i = ∑ j, (selectedReflection p i j : ℂ) * a j
  rw [F.coin_eq_reflection, hm, mul_sub, hb i, Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast at h₁
  fin_cases i
  · simp [selectedReflection, binaryRoot, Real.sqrt_mul hp.le]
    linear_combination 2 * a 0 * h₀
  · simp [selectedReflection, binaryRoot, Real.sqrt_mul hp.le]
    linear_combination 2 * a 1 * h₁

end
end MarkovScattering.PortPlaneSynthesis
