import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite positive realization of the two transverse mode regressions.
This realizes their two-point functions, not their Gaussian higher moments. -/

namespace MarkovScattering.ParticlePhoton
open scoped BigOperators
noncomputable section

abbrev PairModeState := Bool × Bool

def bitSign (s : Bool) : ℝ := if s then 1 else -1

def bitTransfer (ρ : ℝ) (s t : Bool) : ℝ :=
  if s=t then (1+ρ)/2 else (1-ρ)/2

theorem bitTransfer_rows (ρ : ℝ) (s : Bool) : ∑ t, bitTransfer ρ s t = 1 := by
  rw [Fintype.sum_bool]
  cases s <;> simp [bitTransfer] <;> ring

theorem bitTransfer_sign (ρ : ℝ) (s : Bool) :
    (∑ t, bitTransfer ρ s t * bitSign t) = ρ * bitSign s := by
  rw [Fintype.sum_bool]
  cases s <;> simp [bitTransfer,bitSign] <;> ring

theorem bitTransfer_pos (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (s t : Bool) :
    0 < bitTransfer ρ s t := by
  unfold bitTransfer
  split <;> linarith

def transverseKernel (ρ : ℝ) (s t : PairModeState) : ℝ :=
  bitTransfer ρ s.1 t.1 * bitTransfer ρ s.2 t.2

/-- The two transverse regression coordinates evolve under one finite,
strictly positive Markov kernel. -/
theorem transverseKernel_stochastic (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    (∀ s t, 0 < transverseKernel ρ s t) ∧ (∀ s, ∑ t, transverseKernel ρ s t = 1) := by
  refine ⟨fun s t => mul_pos (bitTransfer_pos ρ hρ hρ' s.1 t.1)
    (bitTransfer_pos ρ hρ hρ' s.2 t.2),?_⟩
  intro s
  unfold transverseKernel
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, bitTransfer_rows, mul_one]

def transverseCoordinate (i : Fin 2) (s : PairModeState) : ℝ :=
  if i=0 then bitSign s.1 else bitSign s.2

theorem transverseKernel_coordinate (ρ : ℝ) (i : Fin 2) (s : PairModeState) :
    (∑ t, transverseKernel ρ s t * transverseCoordinate i t) =
      ρ * transverseCoordinate i s := by
  rw [Fintype.sum_prod_type]
  fin_cases i
  · change (∑ x : Bool, ∑ y : Bool, transverseKernel ρ s (x,y) *
      transverseCoordinate 0 (x,y)) = ρ * transverseCoordinate 0 s
    have h (x y : Bool) :
      transverseKernel ρ s (x,y) * transverseCoordinate 0 (x,y) =
        (bitTransfer ρ s.1 x * bitSign x) * bitTransfer ρ s.2 y := by
      simp only [transverseKernel, transverseCoordinate, if_true]
      ring
    simp_rw [h, ← Finset.mul_sum, bitTransfer_rows, mul_one, bitTransfer_sign]
    rfl
  · change (∑ x : Bool, ∑ y : Bool, transverseKernel ρ s (x,y) *
      transverseCoordinate 1 (x,y)) = ρ * transverseCoordinate 1 s
    have h (x y : Bool) :
      transverseKernel ρ s (x,y) * transverseCoordinate 1 (x,y) =
        bitTransfer ρ s.1 x * (bitTransfer ρ s.2 y * bitSign y) := by
      simp [transverseKernel, transverseCoordinate, mul_assoc]
    simp_rw [h, ← Finset.mul_sum, bitTransfer_sign, ← Finset.sum_mul,
      bitTransfer_rows, one_mul]
    rfl

def transverseEvolution (ρ : ℝ) : ℕ → (PairModeState → ℝ) → PairModeState → ℝ
  | 0, f, s => f s
  | n+1, f, s => ∑ t, transverseKernel ρ s t * transverseEvolution ρ n f t

theorem transverseEvolution_coordinate (ρ : ℝ) (i : Fin 2) (n : ℕ) (s : PairModeState) :
    transverseEvolution ρ n (transverseCoordinate i) s = ρ^n * transverseCoordinate i s := by
  induction n generalizing s with
  | zero => simp [transverseEvolution]
  | succ n ih =>
    rw [transverseEvolution, pow_succ]
    simp_rw [ih]
    have h (t : PairModeState) :
        transverseKernel ρ s t * (ρ^n * transverseCoordinate i t) =
          ρ^n * (transverseKernel ρ s t * transverseCoordinate i t) := by ring
    simp_rw [h, ← Finset.mul_sum, transverseKernel_coordinate, mul_assoc]

/-- Two independent stationary transverse coordinates have covariance
ρ^lag times the identity, exactly as in the free Maxwell sector after
normalizing each equal-time variance. -/
theorem transverse_correlation (ρ : ℝ) (n : ℕ) (i j : Fin 2) :
    (1/4 : ℝ) * (∑ s, transverseCoordinate i s *
      transverseEvolution ρ n (transverseCoordinate j) s) =
      if i=j then ρ^n else 0 := by
  simp_rw [transverseEvolution_coordinate]
  rw [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_bool, transverseCoordinate, bitSign] <;> ring

end
end MarkovScattering.ParticlePhoton
