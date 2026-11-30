import MarkovScattering.SpeciesTreeWardLocal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-! A scalar Compton check with a right-angle outgoing photon. The
longitudinal cubic-only observation is nonzero, and the seagull cancels it. -/

namespace MarkovScattering.SpeciesTree.Ward.Compton

open Matrix
noncomputable section

/-- Metric in the time direction and two spatial directions. -/
def metric (μ ν : Fin 3) : ℂ := if μ = ν then if μ = 0 then 1 else -1 else 0

def p : Fin 3 → ℂ := ![1,0,0]
def k : Fin 3 → ℂ := ![1,1,0]
def q : Fin 3 → ℂ := ![-(1/2),0,-(1/2)]
def e : Fin 3 → ℂ := ![0,1,0]

def before (μ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p μ, 0; 0, p μ + q μ]

def after (μ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p μ + k μ, 0; 0, p μ + k μ + q μ]

def unmarked (μ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, e μ; 0, 0]

/-- With all photon momenta signed into the scalar line, the outgoing
photon has momentum -q, transverse to e. Both photons are null. -/
theorem photon_kinematics :
    (∑ μ, ∑ ν, metric μ ν * k μ * k ν) = 0 ∧
    (∑ μ, ∑ ν, metric μ ν * q μ * q ν) = 0 ∧
    (∑ μ, ∑ ν, metric μ ν * q μ * e ν) = 0 := by
  norm_num [Fin.sum_univ_succ,metric,k,q,e]

theorem kinetic_before : kinetic metric 1 (before+unmarked) = !![0,0;0,-1] := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [kinetic,contract,Fin.sum_univ_succ,Matrix.mul_apply,metric,before,unmarked,p,q,e,
      Matrix.one_apply]

theorem kinetic_after : kinetic metric 1 (after+unmarked) = !![2,-2;0,0] := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [kinetic,contract,Fin.sum_univ_succ,Matrix.mul_apply,metric,after,unmarked,p,k,q,e,
      Matrix.one_apply]

theorem cubic_marked : marked metric before after k = !![2,0;0,1] := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [marked,contract,scalarComponents,Fin.sum_univ_succ,Matrix.mul_apply,metric,before,after,p,k,q,
      Matrix.one_apply]

theorem seagull_marked :
    contract metric unmarked (scalarComponents k) + contract metric (scalarComponents k) unmarked =
      !![0,-2;0,0] := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [contract,scalarComponents,Fin.sum_univ_succ,Matrix.mul_apply,metric,unmarked,k,e,
      Matrix.one_apply]

private theorem check_matrix (B : Matrix (Fin 2) (Fin 2) ℂ) :
    lineObserve Fin.val 1 !![0,0;0,-1] !![2,-2;0,0] B 0 1 = B 0 0 + B 0 1 := by
  rw [lineObserve_eq_localCurrents (Fin.val : Fin 2 → ℕ) 1 !![0,0;0,-1] !![2,-2;0,0]
    B 0 1 rfl rfl (fun i => by omega)]
  have low : lower (Fin.val : Fin 2 → ℕ) 1 = {0} := by
    ext i
    fin_cases i <;> simp [lower]
  have high : lower (fun i : Fin 2 => 1-i.val) 0 = {1} := by
    ext i
    fin_cases i <;> simp [lower]
  have hl : leftCurrent Fin.val (!![0,0;0,-1] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    rw [leftCurrent_rec _ _ _ _ (by decide),low]
    simp [leftCurrent_source]
  have hr : rightCurrent Fin.val 1 (!![2,-2;0,0] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    change leftCurrent (fun i : Fin 2 => 1-i.val)
      (!![2,-2;0,0] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ 1 0 = 1
    rw [leftCurrent_rec _ _ _ _ (by decide),high]
    norm_num [leftCurrent_source]
  have hr' : rightCurrent Fin.val 1 (!![2,-2;0,0] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 :=
    leftCurrent_source _ _ _
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,hl,hr,hr',leftCurrent_source]

/-- At these physical two-photon momenta, dropping the marked seagull
gives 2 in the longitudinal reading. Restoring minimal coupling gives 0. -/
theorem longitudinal_seagull_control :
    lineObserve Fin.val 1 (kinetic metric 1 (before+unmarked)) (kinetic metric 1 (after+unmarked))
        (marked metric before after k) 0 1 = 2 ∧
    lineObserve Fin.val 1 (kinetic metric 1 (before+unmarked)) (kinetic metric 1 (after+unmarked))
        (marked metric (before+unmarked) (after+unmarked) k) 0 1 = 0 := by
  simp only [kinetic_before,kinetic_after,marked_eq_cubic_add_seagull,add_assoc,
    cubic_marked,seagull_marked,check_matrix]
  norm_num

/-- At the same kinematics the Ward condition selects the relative
minimal-coupling coefficient among scalar multiples of the seagull. -/
theorem longitudinal_selects_seagull_coefficient (coefficient : ℂ) :
    lineObserve Fin.val 1 (kinetic metric 1 (before+unmarked)) (kinetic metric 1 (after+unmarked))
      (marked metric before after k + coefficient •
        (contract metric unmarked (scalarComponents k) + contract metric (scalarComponents k) unmarked))
      0 1 = 0 ↔ coefficient = 1 := by
  simp only [kinetic_before,kinetic_after,cubic_marked,seagull_marked,check_matrix,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  constructor
  · intro h
    norm_num at h
    linear_combination (-1/2 : ℂ) * h
  · rintro rfl
    norm_num

end
end MarkovScattering.SpeciesTree.Ward.Compton
