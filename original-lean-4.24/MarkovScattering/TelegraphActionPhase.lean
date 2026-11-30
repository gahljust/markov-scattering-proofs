import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Signed marks on the telegraph flip process

An attempted flip acts on a four-state phase register as well as on velocity.
Forgetting the register gives the same flip for either mark. Observing its
first character gives opposite imaginary off-diagonal coefficients at the
same attempt rate and a common diagonal Poisson compensator.
-/

namespace MarkovScattering.Spacetime

noncomputable section

/-- The mark determines the direction around the phase register. -/
def telegraphMarkedFlip (positive : Bool) (x : Bool × ZMod 4) : Bool × ZMod 4 :=
  (!x.1, if positive then x.2 + 1 else x.2 - 1)

open scoped BigOperators

/-- The unobserved marked chain has real Bernoulli transition probabilities. -/
def telegraphMarkedKernel (p : ℝ) (positive : Bool) (x y : Bool × ZMod 4) : ℝ :=
  (if y = x then 1 - p else 0) + (if y = telegraphMarkedFlip positive x then p else 0)

theorem telegraphMarkedKernel_stochastic {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (positive : Bool) (x : Bool × ZMod 4) :
    (∀ y, 0 ≤ telegraphMarkedKernel p positive x y) ∧
      (∑ y, telegraphMarkedKernel p positive x y) = 1 := by
  constructor
  · intro y
    unfold telegraphMarkedKernel
    exact add_nonneg (by split <;> simp_all) (by split <;> simp_all)
  · simp [telegraphMarkedKernel, Finset.sum_add_distrib]

/-- A Bernoulli step uses the identity on a non-attempt and the marked flip on an attempt. -/
def telegraphMarkedStep (p : ℂ) (positive : Bool) (f : Bool × ZMod 4 → ℂ)
    (x : Bool × ZMod 4) : ℂ :=
  (1 - p) * f x + p * f (telegraphMarkedFlip positive x)

theorem telegraphMarkedStep_eq_kernel_sum (p : ℝ) (positive : Bool)
    (f : Bool × ZMod 4 → ℂ) (x : Bool × ZMod 4) :
    telegraphMarkedStep (p : ℂ) positive f x =
      ∑ y, (telegraphMarkedKernel p positive x y : ℂ) * f y := by
  simp [telegraphMarkedStep, telegraphMarkedKernel, add_mul, Finset.sum_add_distrib,
    apply_ite (fun r : ℝ => (r : ℂ)), ite_mul]

/-- The rate operator for Poisson attempts with transition given by the marked flip. -/
def telegraphMarkedGenerator (g : ℝ) (positive : Bool) (f : Bool × ZMod 4 → ℂ)
    (x : Bool × ZMod 4) : ℂ :=
  (g : ℂ) * (f (telegraphMarkedFlip positive x) - f x)

def telegraphPhaseCharacter (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val

def telegraphMarkWeight (positive : Bool) : ℂ :=
  if positive then Complex.I else -Complex.I

theorem telegraphPhaseCharacter_markedFlip (positive : Bool) (x : Bool × ZMod 4) :
    telegraphPhaseCharacter (telegraphMarkedFlip positive x).2 =
      telegraphMarkWeight positive * telegraphPhaseCharacter x.2 := by
  obtain ⟨v, k⟩ := x
  cases positive <;> fin_cases k
  all_goals
    first
    | change Complex.I ^ 3 = -Complex.I * Complex.I ^ 0
    | change Complex.I ^ 0 = -Complex.I * Complex.I ^ 1
    | change Complex.I ^ 1 = -Complex.I * Complex.I ^ 2
    | change Complex.I ^ 2 = -Complex.I * Complex.I ^ 3
    | change Complex.I ^ 1 = Complex.I * Complex.I ^ 0
    | change Complex.I ^ 2 = Complex.I * Complex.I ^ 1
    | change Complex.I ^ 3 = Complex.I * Complex.I ^ 2
    | change Complex.I ^ 0 = Complex.I * Complex.I ^ 3
    simp [Complex.I_sq, Complex.I_pow_three, Complex.I_mul_I]

/-- The positive transition is the same Bernoulli flip for either phase mark. -/
theorem telegraphMarkedStep_projection (p : ℂ) (positive : Bool) (f : Bool → ℂ)
    (x : Bool × ZMod 4) :
    telegraphMarkedStep p positive (fun y => f y.1) x =
      (1 - p) * f x.1 + p * f (!x.1) := rfl

/-- Projection of the attempt generator gives the ordinary velocity flip generator. -/
theorem telegraphMarkedGenerator_projection (g : ℝ) (positive : Bool) (f : Bool → ℂ)
    (x : Bool × ZMod 4) :
    telegraphMarkedGenerator g positive (fun y => f y.1) x =
      (g : ℂ) * (f (!x.1) - f x.1) := rfl

/-- Character reduction preserves the common compensator and inserts the mark only
in the off-diagonal flip coefficient. -/
theorem telegraphMarkedGenerator_character (g : ℝ) (positive : Bool) (f : Bool → ℂ)
    (x : Bool × ZMod 4) :
    telegraphMarkedGenerator g positive (fun y => telegraphPhaseCharacter y.2 * f y.1) x =
      telegraphPhaseCharacter x.2 *
        ((g : ℂ) * telegraphMarkWeight positive * f (!x.1) - (g : ℂ) * f x.1) := by
  simp only [telegraphMarkedGenerator]
  rw [telegraphPhaseCharacter_markedFlip]
  change (g : ℂ) *
    (telegraphMarkWeight positive * telegraphPhaseCharacter x.2 * f (!x.1) -
      telegraphPhaseCharacter x.2 * f x.1) = _
  ring

end

end MarkovScattering.Spacetime
