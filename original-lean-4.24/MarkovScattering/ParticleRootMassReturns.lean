import MarkovScattering.ParticleRootMassFamily
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Sqrt

/-! A family-blind return survey: randomize which of three family labels
starts the walk, then report only whether the final label equals the start.
One and two mass-event returns determine both nonconstant family gains. The
third return supplies a test not used in fitting the gains. -/

namespace MarkovScattering.ParticleRootMass

open scoped BigOperators

noncomputable section

/-- Hold rate and all three distinct transposition rates (indexed by their
fixed point); divide event rates by the total before passing them here. -/
def allFamilyMatrix (h a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![h+a,c,b; c,h+b,a; b,a,h+c]

def spread (a b c : ℝ) : ℝ := a*a + b*b + c*c - a*b - b*c - c*a

theorem spread_nonneg (a b c : ℝ) : 0 ≤ spread a b c := by
  unfold spread
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

def returnRate (T : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) : ℝ := (T^n).trace/3

private theorem trace_one (h a b c : ℝ) (norm : h+a+b+c=1) :
    3 * returnRate (allFamilyMatrix h a b c) 1 = 1 + 2*h := by
  simp [returnRate, Matrix.trace, Matrix.diag, allFamilyMatrix, Fin.sum_univ_succ]
  linarith

private theorem trace_two (h a b c : ℝ) (norm : h+a+b+c=1) :
    3 * returnRate (allFamilyMatrix h a b c) 2 = 1 + 2*h^2 + 2*spread a b c := by
  unfold returnRate
  simp [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, allFamilyMatrix,
    Fin.sum_univ_succ, spread]
  linear_combination (1+h+a+b+c)*norm

/-- Characteristic polynomial with the eigenvalue one divided out,
computed via the determinant including the singular test at all t. -/
theorem family_det (h a b c : ℝ) (norm : h+a+b+c=1) (t : ℝ) :
    (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - allFamilyMatrix h a b c).det =
      (t-1)*((t-h)^2-spread a b c) := by
  simp [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply,
    allFamilyMatrix, spread, smul_eq_mul]
  have hc : c = 1 - h - a - b := by linarith
  rw [hc]
  ring

/-- Infer the hold rate and squared splitting from two return probabilities,
without identifying any physical family label. -/
theorem two_returns_identify (h a b c : ℝ) (norm : h+a+b+c=1) :
    let T := allFamilyMatrix h a b c
    let center := (3*returnRate T 1-1)/2
    let variance := (3*returnRate T 2-1)/2-center^2
    center = h ∧ variance = spread a b c := by
  dsimp only
  rw [trace_one _ _ _ _ norm, trace_two _ _ _ _ norm]
  constructor <;> ring

/-- A third independent return must obey a constraint fixed by the first two. -/
theorem heldout_return (h a b c : ℝ) (norm : h+a+b+c=1) :
    let T := allFamilyMatrix h a b c
    let t₁ := 3*returnRate T 1-1
    let t₂ := 3*returnRate T 2-1
    2*(3*returnRate T 3-1) = t₁*(3*t₂-t₁^2) := by
  dsimp only
  rw [trace_one _ _ _ _ norm, trace_two _ _ _ _ norm]
  unfold returnRate
  simp [pow_succ, Matrix.trace, Matrix.diag, Matrix.mul_apply, allFamilyMatrix,
    Fin.sum_univ_succ, spread]
  linear_combination (2*((h+a+b+c)^2+(h+a+b+c)+1))*norm

theorem measured_zeros (h a b c : ℝ) (norm : h+a+b+c=1) (t : ℝ) :
    (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - allFamilyMatrix h a b c).det = 0 ↔
      t = 1 ∨ t = h - Real.sqrt (spread a b c) ∨ t = h + Real.sqrt (spread a b c) := by
  rw [family_det _ _ _ _ norm, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hs := Real.sq_sqrt (spread_nonneg a b c)
  have hr : (t-h)^2 = spread a b c ↔ (t-h)^2 = (Real.sqrt (spread a b c))^2 := by rw [hs]
  rw [hr, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (ht|ht|ht)
    · exact Or.inl ht
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rintro (ht|ht|ht)
    · exact Or.inl ht
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))

theorem spread_zero_iff (a b c : ℝ) : spread a b c = 0 ↔ a=b ∧ b=c := by
  unfold spread
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),
      sq_eq_zero_iff.mp (show (a-b)^2 = 0 by
        nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]),
      sq_eq_zero_iff.mp (show (b-c)^2 = 0 by
        nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)])]
  · rintro ⟨rfl,rfl⟩
    ring

/-- Holding and anisotropy are both necessary to split the absolute
nonconstant rest gaps. A sign difference alone does not split masses. -/
theorem nonconstant_masses_distinct (h a b c clock : ℝ) (hc : clock ≠ 0) :
    (clock*(h+Real.sqrt (spread a b c)))^2 ≠ (clock*(h-Real.sqrt (spread a b c)))^2 ↔
      h ≠ 0 ∧ ¬(a=b ∧ b=c) := by
  have hs := spread_nonneg a b c
  have hf : (clock*(h+Real.sqrt (spread a b c)))^2 -
      (clock*(h-Real.sqrt (spread a b c)))^2 = 4*clock^2*h*Real.sqrt (spread a b c) := by ring
  rw [← sub_ne_zero, hf]
  simp [hc, Real.sqrt_eq_zero hs, spread_zero_iff]

end
end MarkovScattering.ParticleRootMass
