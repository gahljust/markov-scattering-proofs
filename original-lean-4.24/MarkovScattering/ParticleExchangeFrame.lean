import MarkovScattering.ParticleDiracLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A virtual photon tested between conserved currents. Two infinitesimal
Lorentz transformations fixing the transfer determine its entire bilinear
exchange from one transverse reading. -/

namespace MarkovScattering.ParticleExchange
open Matrix
noncomputable section

abbrev CurrentCoordinates := Fin 3 → ℂ
abbrev CurrentForm := Matrix (Fin 3) (Fin 3) ℂ

/-- At transfer (ω,0,0,κ), the independent current coordinates are density
and the two transverse components. The spatial longitudinal component is
(ω/κ) times the density for a contravariant conserved current. -/
def mixingX (a : ℂ) : CurrentForm := !![0, 1, 0; a, 0, 0; 0, 0, 0]
def mixingY (a : ℂ) : CurrentForm := !![0, 0, 1; 0, 0, 0; a, 0, 0]

abbrev SpaceForm := Matrix (Fin 4) (Fin 4) ℂ
def metric : SpaceForm := !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,-1]
def frameX (r : ℂ) : SpaceForm := !![0,1,0,0; 1,0,0,-r; 0,0,0,0; 0,r,0,0]
def frameY (r : ℂ) : SpaceForm := !![0,0,1,0; 0,0,0,0; 1,0,0,-r; 0,0,r,0]
def liftCurrent (r : ℂ) (u : CurrentCoordinates) : Fin 4 → ℂ :=
  ![u 0, u 1, u 2, r*u 0]

/-- The two generators preserve the Minkowski metric infinitesimally. -/
theorem frame_lorentz (r : ℂ) :
    (frameX r).transpose * metric + metric * frameX r = 0 ∧
    (frameY r).transpose * metric + metric * frameY r = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [frameX,frameY,metric,Matrix.transpose_apply,Matrix.add_apply,Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- They fix the transferred four-momentum, and preserve its conserved
current subspace with exactly the restrictions used by the frame test. -/
theorem frame_action (r κ : ℂ) (u : CurrentCoordinates) :
    frameX r *ᵥ ![r*κ,0,0,κ] = 0 ∧ frameY r *ᵥ ![r*κ,0,0,κ] = 0 ∧
    frameX r *ᵥ liftCurrent r u = liftCurrent r (mixingX (1-r^2) *ᵥ u) ∧
    frameY r *ᵥ liftCurrent r u = liftCurrent r (mixingY (1-r^2) *ᵥ u) := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [frameX,frameY,mixingX,mixingY,liftCurrent,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ] <;> ring

def preserves (H B : CurrentForm) : Prop := H.transpose * B + B * H = 0

def frameInvariant (a : ℂ) (B : CurrentForm) : Prop :=
  preserves (mixingX a) B ∧ preserves (mixingY a) B

def completedForm (a T : ℂ) : CurrentForm := !![-a*T, 0, 0; 0, T, 0; 0, 0, T]

theorem completedForm_invariant (a T : ℂ) : frameInvariant a (completedForm a T) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mixingX, mixingY, completedForm, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.transpose_apply] <;> ring

/-- Rigidity applies to every complex bilinear form, including initially
asymmetric forms and density–transverse mixing. -/
theorem invariant_iff (a : ℂ) (ha : a ≠ 0) (B : CurrentForm) :
    frameInvariant a B ↔ B = completedForm a (B 1 1) := by
  constructor
  · rintro ⟨hx,hy⟩
    have x (i j : Fin 3) := congrFun (congrFun hx i) j
    have y (i j : Fin 3) := congrFun (congrFun hy i) j
    have h00 := x 0 1
    have h02 := x 1 2
    have h20 := x 2 1
    have h12 := x 0 2
    have h21 := y 0 1
    have h10 := y 1 2
    have h01 := y 2 1
    have h22 := y 0 2
    simp [mixingX, mixingY, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, ha] at h00 h02 h20 h12 h21 h10 h01 h22
    have hd : B 2 2 = B 1 1 := by
      apply mul_left_cancel₀ ha
      linear_combination h22 - h00
    have ht : B 0 0 = -a * B 1 1 := by linear_combination h00
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [completedForm, h02, h20, h12, h21, h10, h01, hd, ht]
  · intro h
    exact h ▸ completedForm_invariant a (B 1 1)

/-- The spatial density response forced by frame agreement is independent of energy. -/
theorem density_from_transverse (ω κ : ℂ) (hκ : κ ≠ 0) (hreg : κ^2 - ω^2 ≠ 0) :
    -(1 - (ω/κ)^2) * (κ^2 - ω^2)⁻¹ = -(κ^2)⁻¹ := by
  field_simp

theorem nonnull_ratio (ω κ : ℂ) (hκ : κ ≠ 0) (hreg : κ^2 - ω^2 ≠ 0) :
    1 - (ω/κ)^2 ≠ 0 := by
  intro h
  apply hreg
  field_simp at h
  linear_combination h

/-- One transverse calibration and the two frame tests determine nine
matrix entries, including the density term for virtual exchange. -/
theorem uniquely_completes (ω κ : ℂ) (hκ : κ ≠ 0) (hreg : κ^2 - ω^2 ≠ 0)
    (B : CurrentForm) (hB : frameInvariant (1-(ω/κ)^2) B)
    (hT : B 1 1 = (κ^2-ω^2)⁻¹) :
    B = !![-(κ^2)⁻¹, 0, 0; 0, (κ^2-ω^2)⁻¹, 0; 0, 0, (κ^2-ω^2)⁻¹] := by
  have h := (invariant_iff _ (nonnull_ratio ω κ hκ hreg) B).mp hB
  simpa only [completedForm, hT, density_from_transverse ω κ hκ hreg] using h

end
end MarkovScattering.ParticleExchange
