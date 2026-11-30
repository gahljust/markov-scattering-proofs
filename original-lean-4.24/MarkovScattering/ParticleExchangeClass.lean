import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MarkovScattering.ParticleExchangeReadout
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Moment certificate for measured transverse modes

This class is defined by the marked observables and the stationary correlation
experiment. Strictly positive stationary weights and detailed balance make
two successive lags sufficient to certify each actual eigenmode.
-/

namespace MarkovScattering.ParticleExchangeClass

open scoped BigOperators

variable {X : Type*} [Fintype X]

def pairing (π : X → ℝ) (f g : X → ℝ) : ℝ := ∑ x, π x * f x * g x

def step (P : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ := ∑ y, P x y * f y

def iterate (P : X → X → ℝ) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | n + 1 => step P (iterate P f n)

def correlation (π : X → ℝ) (P : X → X → ℝ) (f g : X → ℝ) (n : ℕ) : ℝ :=
  pairing π f (iterate P g n)

def Balances (π : X → ℝ) (P : X → X → ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

theorem pairing_symm (π : X → ℝ) (f g : X → ℝ) : pairing π f g = pairing π g f := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem step_adjoint (π : X → ℝ) (P : X → X → ℝ) (h : Balances π P)
    (f g : X → ℝ) : pairing π f (step P g) = pairing π (step P f) g := by
  unfold pairing step
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (π y * P y x) * f y * g x := by ring
    _ = (π x * P x y) * f y * g x := by rw [h]
    _ = _ := by ring

theorem correlation_two (π : X → ℝ) (P : X → X → ℝ) (h : Balances π P)
    (f : X → ℝ) : correlation π P f f 2 = pairing π (step P f) (step P f) :=
  step_adjoint π P h f (step P f)

/-- The lag-two residual is a sum of squared errors at the actual sites. -/
theorem moment_residual (π : X → ℝ) (P : X → X → ℝ) (h : Balances π P)
    (f : X → ℝ) (ρ : ℝ) :
    (∑ x, π x * (step P f x - ρ * f x)^2) =
      correlation π P f f 2 - 2 * ρ * correlation π P f f 1 +
        ρ^2 * correlation π P f f 0 := by
  rw [correlation_two π P h]
  change _ = pairing π (step P f) (step P f) - 2 * ρ * pairing π f (step P f) +
    ρ^2 * pairing π f f
  unfold pairing
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem iterate_eigen (P : X → X → ℝ) (f : X → ℝ) (ρ : ℝ)
    (hf : ∀ x, step P f x = ρ * f x) (n : ℕ) (x : X) :
    iterate P f n x = ρ^n * f x := by
  induction n generalizing x with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate]
    unfold step
    simp_rw [ih]
    have ht : (∑ y, P x y * (ρ ^ n * f y)) = ρ ^ n * step P f x := by
      unfold step
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [ht, hf x, pow_succ]
    ring

theorem correlation_eigen (π : X → ℝ) (P : X → X → ℝ) (f g : X → ℝ) (ρ : ℝ)
    (hg : ∀ x, step P g x = ρ * g x) (n : ℕ) :
    correlation π P f g n = ρ^n * pairing π f g := by
  unfold correlation pairing
  simp_rw [iterate_eigen P g ρ hg n]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- A reversible finite chain realizes the calibrated physical direction
exactly when its first two autocorrelations match the specified geometric law. -/
theorem eigen_iff_two_lags (π : X → ℝ) (P : X → X → ℝ) (hpos : ∀ x, 0 < π x)
    (h : Balances π P) (f : X → ℝ) (ρ : ℝ) (hunit : pairing π f f = 1) :
    (∀ x, step P f x = ρ * f x) ↔
      correlation π P f f 1 = ρ ∧ correlation π P f f 2 = ρ^2 := by
  constructor
  · intro hf
    simp [correlation_eigen π P f f ρ hf, hunit]
  · rintro ⟨h₁,h₂⟩ x
    have hz : (∑ y, π y * (step P f y - ρ * f y)^2) = 0 := by
      rw [moment_residual π P h f ρ, h₁, h₂, show correlation π P f f 0 = 1 from hunit]
      ring
    have hx : π x * (step P f x - ρ * f x)^2 ≤ 0 := by
      rw [← hz]
      apply Finset.single_le_sum (f := fun y => π y * (step P f y - ρ * f y)^2) _ (Finset.mem_univ x)
      intro y _
      exact mul_nonneg (hpos y).le (sq_nonneg _)
    have hx' : (step P f x - ρ * f x)^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hx (hpos x)
    nlinarith

theorem full_transverse_correlations {I : Type*} [DecidableEq I]
    (π : X → ℝ) (P : X → X → ℝ) (hpos : ∀ x, 0 < π x) (h : Balances π P)
    (f : I → X → ℝ) (ρ : ℝ)
    (hor : ∀ i j, pairing π (f i) (f j) = if i = j then 1 else 0)
    (hs : ∀ i, correlation π P (f i) (f i) 1 = ρ ∧ correlation π P (f i) (f i) 2 = ρ^2) :
    ∀ i j n, correlation π P (f i) (f j) n = if i = j then ρ^n else 0 := by
  intro i j n
  have hj := (eigen_iff_two_lags π P hpos h (f j) ρ (by simp [hor])).2 (hs j)
  rw [correlation_eigen π P (f i) (f j) ρ hj, hor]
  split <;> simp

/-- The two measured lags are exactly equivalent to the full matrix of
transverse correlations on the stated reversible class. -/
theorem transverse_iff_two_lags {I : Type*} [DecidableEq I]
    (π : X → ℝ) (P : X → X → ℝ) (hpos : ∀ x, 0 < π x) (h : Balances π P)
    (f : I → X → ℝ) (ρ : ℝ)
    (hor : ∀ i j, pairing π (f i) (f j) = if i = j then 1 else 0) :
    (∀ i j n, correlation π P (f i) (f j) n = if i = j then ρ^n else 0) ↔
      (∀ i, correlation π P (f i) (f i) 1 = ρ ∧ correlation π P (f i) (f i) 2 = ρ^2) := by
  constructor
  · intro hn i
    exact ⟨by simpa using hn i i 1, by simpa using hn i i 2⟩
  · exact full_transverse_correlations π P hpos h f ρ hor

/-- Every chain passing the two-lag test has the same convergent bilateral
transverse reading as the reference Maxwell chain. The common gain and
impulse normalization are supplied by the Maxwell calibration. -/
theorem calibrated_bilateral_of_two_lags
    (π : X → ℝ) (P : X → X → ℝ) (hpos : ∀ x, 0 < π x) (h : Balances π P)
    (f : X → ℝ) (hunit : pairing π f f = 1) (δ ν z : ℝ)
    (hz : z ≠ 0) (hf : ‖ParticlePhoton.maxwellRho δ ν * z‖ < 1)
    (hb : ‖ParticlePhoton.maxwellRho δ ν * z⁻¹‖ < 1)
    (h₁ : correlation π P f f 1 = ParticlePhoton.maxwellRho δ ν)
    (h₂ : correlation π P f f 2 = (ParticlePhoton.maxwellRho δ ν)^2) :
    let ρ := ParticlePhoton.maxwellRho δ ν
    ParticleExchange.impulseScale δ ρ *
      ((∑' n : ℕ, correlation π P f f n * z^n) +
       (∑' n : ℕ, correlation π P f f n * (z⁻¹)^n) - 1) =
      ParticleExchange.transferReading δ ρ (z + z⁻¹) := by
  dsimp only
  have he := (eigen_iff_two_lags π P hpos h f _ hunit).mpr ⟨h₁, h₂⟩
  have hmatch (n : ℕ) : correlation π P f f n = ParticleExchange.measuredMoment δ ν n := by
    rw [correlation_eigen π P f f _ he, ParticleExchange.measuredMoment_eq, hunit, mul_one]
  simp_rw [hmatch]
  exact ParticleExchange.bilateral_reading δ ν z hz hf hb

/-- At zero frequency, the actual positive-time data produce the same
static transverse susceptibility as the calibrated Maxwell chain. -/
theorem calibrated_static_of_two_lags
    (π : X → ℝ) (P : X → X → ℝ) (hpos : ∀ x, 0 < π x) (h : Balances π P)
    (f : X → ℝ) (hunit : pairing π f f = 1) (δ ν : ℝ)
    (hδ : 0 < δ) (hν : 0 < ν)
    (h₁ : correlation π P f f 1 = ParticlePhoton.maxwellRho δ ν)
    (h₂ : correlation π P f f 2 = (ParticlePhoton.maxwellRho δ ν)^2) :
    ParticleExchange.impulseScale δ (ParticlePhoton.maxwellRho δ ν) *
      (2*(∑' n : ℕ, correlation π P f f n)-1) = (ν^2)⁻¹ := by
  have he := (eigen_iff_two_lags π P hpos h f _ hunit).mpr ⟨h₁, h₂⟩
  have hmatch (n : ℕ) : correlation π P f f n = ParticleExchange.measuredMoment δ ν n := by
    rw [correlation_eigen π P f f _ he, ParticleExchange.measuredMoment_eq, hunit, mul_one]
  simp_rw [hmatch]
  exact ParticleExchange.static_measured δ ν hδ hν

end MarkovScattering.ParticleExchangeClass
