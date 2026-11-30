import MarkovScattering.ParticleExchangeClass
import Mathlib.Data.Real.Sqrt

/-! Quantitative stability of calibrated transverse correlations. -/

namespace MarkovScattering.ParticleExchangeClass

open scoped BigOperators

variable {X : Type*} [Fintype X]

def energy (π : X → ℝ) (f : X → ℝ) : ℝ := ∑ x, π x * (f x)^2

theorem energy_nonneg (π : X → ℝ) (hp : ∀ x, 0 ≤ π x) (f : X → ℝ) :
    0 ≤ energy π f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (sq_nonneg _))

theorem pairing_abs_le (π : X → ℝ) (hp : ∀ x, 0 ≤ π x) (f g : X → ℝ) :
    |pairing π f g| ≤ Real.sqrt (energy π f) * Real.sqrt (energy π g) := by
  have hin (a b : X → ℝ) :
      (∑ x, (Real.sqrt (π x) * a x) * (Real.sqrt (π x) * b x)) = pairing π a b := by
    unfold pairing
    apply Finset.sum_congr rfl
    intro x _
    calc
      _ = (Real.sqrt (π x))^2 * a x * b x := by ring
      _ = _ := by rw [Real.sq_sqrt (hp x)]
  have hn (a : X → ℝ) : (∑ x, (Real.sqrt (π x) * a x)^2) = energy π a := by
    unfold energy
    simp only [mul_pow, Real.sq_sqrt (hp _)]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (π x) * f x) (fun x => Real.sqrt (π x) * g x)
  rw [hin, hn, hn] at hsq
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (energy_nonneg π hp f), Real.sq_sqrt (energy_nonneg π hp g)]
  exact hsq

def RowStochastic (P : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

theorem energy_contract (π : X → ℝ) (hp : ∀ x, 0 ≤ π x)
    (P : X → X → ℝ) (hP : RowStochastic P)
    (hstat : ∀ y, ∑ x, π x * P x y = π y) (f : X → ℝ) :
    energy π (step P f) ≤ energy π f := by
  have jensen (x : X) : (step P f x)^2 ≤ ∑ y, P x y * (f y)^2 := by
    have h := pairing_abs_le (P x) (hP.1 x) (fun _ => 1) f
    simp only [pairing, mul_one, energy, one_pow, hP.2 x, Real.sqrt_one, one_mul] at h
    change |step P f x| ≤ _ at h
    have hsq := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr h
    change |step P f x|^2 ≤ (Real.sqrt (energy (P x) f))^2 at hsq
    rwa [sq_abs, Real.sq_sqrt (energy_nonneg (P x) (hP.1 x) f)] at hsq
  unfold energy
  calc
    _ ≤ ∑ x, π x * ∑ y, P x y * (f y)^2 :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (jensen x) (hp x))
    _ = ∑ y, π y * (f y)^2 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hstat]

theorem stationary_of_balance (π : X → ℝ) (P : X → X → ℝ)
    (hP : RowStochastic P) (hB : Balances π P) (y : X) :
    ∑ x, π x * P x y = π y := by
  calc
    _ = ∑ x, π y * P y x := Finset.sum_congr rfl (fun x _ => hB x y)
    _ = _ := by rw [← Finset.mul_sum, hP.2 y, mul_one]

theorem iterate_energy_contract (π : X → ℝ) (hp : ∀ x, 0 ≤ π x)
    (P : X → X → ℝ) (hP : RowStochastic P) (hB : Balances π P) (f : X → ℝ) (n : ℕ) :
    energy π (iterate P f n) ≤ energy π f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (energy_contract π hp P hP (stationary_of_balance π P hP hB) _).trans ih

private theorem iterate_step (P : X → X → ℝ) (f : X → ℝ) (n : ℕ) :
    iterate P (step P f) n = iterate P f (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step P) ih

private theorem iterate_sub_scale (P : X → X → ℝ) (f g : X → ℝ) (a : ℝ) (n : ℕ) (x : X) :
    iterate P (fun y => f y - a*g y) n x = iterate P f n x - a*iterate P g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, step, ih, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    ring

def residual (π : X → ℝ) (P : X → X → ℝ) (g : X → ℝ) (ρ : ℝ) : ℝ :=
  correlation π P g g 2 - 2*ρ*correlation π P g g 1 + ρ^2*correlation π P g g 0

/-- The true first two moments bound any later marked correlation. -/
theorem correlation_stability (π : X → ℝ) (hp : ∀ x, 0 ≤ π x)
    (P : X → X → ℝ) (hP : RowStochastic P) (hB : Balances π P)
    (f g : X → ℝ) (ρ : ℝ) (n : ℕ) :
    |correlation π P f g n - ρ^n * correlation π P f g 0| ≤
      Real.sqrt (energy π f) * Real.sqrt (residual π P g ρ) *
        ∑ j ∈ Finset.range n, |ρ|^j := by
  let r := fun x => step P g x - ρ*g x
  have her : energy π r = residual π P g ρ := moment_residual π P hB g ρ
  let C := correlation π P f g
  let b := Real.sqrt (energy π f) * Real.sqrt (residual π P g ρ)
  have hb : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrec (m : ℕ) : C (m+1) - ρ * C m = pairing π f (iterate P r m) := by
    unfold C correlation pairing
    simp_rw [r, iterate_sub_scale P (step P g) g ρ, iterate_step]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hterms (m : ℕ) : |C (m+1) - ρ * C m| ≤ b := by
    rw [hrec]
    refine (pairing_abs_le π hp f _).trans ?_
    unfold b
    rw [← her]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (iterate_energy_contract π hp P hP hB r m))
      (Real.sqrt_nonneg _)
  change |C n - ρ^n * C 0| ≤ b * ∑ j ∈ Finset.range n, |ρ|^j
  induction n with
  | zero => simp
  | succ n ih =>
    have split : C (n+1) - ρ^(n+1) * C 0 =
        (C (n+1) - ρ * C n) + ρ * (C n - ρ^n * C 0) := by
      rw [pow_succ]
      ring
    rw [split]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have h := add_le_add (hterms n) (mul_le_mul_of_nonneg_left ih (abs_nonneg ρ))
    refine h.trans ?_
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ, ← Finset.sum_mul]
    ring_nf
    exact le_rfl

/-- Known error bars on three moment estimates give a deterministic upper
bound on the true residual. This makes no claim about how the bars were obtained. -/
theorem residual_upper_of_moment_errors (π : X → ℝ) (P : X → X → ℝ)
    (g : X → ℝ) (ρ c₀ c₁ c₂ e₀ e₁ e₂ : ℝ)
    (h₀ : |correlation π P g g 0 - c₀| ≤ e₀)
    (h₁ : |correlation π P g g 1 - c₁| ≤ e₁)
    (h₂ : |correlation π P g g 2 - c₂| ≤ e₂) :
    residual π P g ρ ≤ c₂ - 2*ρ*c₁ + ρ^2*c₀ + e₂ + 2 * |ρ| * e₁ + ρ^2*e₀ := by
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp h₀).2 (sq_nonneg ρ)
  have hc := (abs_le.mp h₂).2
  have hb : (-2 * ρ) * (correlation π P g g 1 - c₁) ≤ 2 * |ρ| * e₁ := calc
    _ ≤ |(-2 * ρ) * (correlation π P g g 1 - c₁)| := le_abs_self _
    _ = 2 * |ρ| * |correlation π P g g 1 - c₁| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num) (abs_nonneg ρ))
  unfold residual
  linarith only [ha, hb, hc]

/-- Any independently certified upper bound on the residual can be used
in the all-lag guarantee. -/
theorem correlation_stability_with_upper (π : X → ℝ) (hp : ∀ x, 0 ≤ π x)
    (P : X → X → ℝ) (hP : RowStochastic P) (hB : Balances π P)
    (f g : X → ℝ) (ρ upper : ℝ) (hu : residual π P g ρ ≤ upper) (n : ℕ) :
    |correlation π P f g n - ρ^n * correlation π P f g 0| ≤
      Real.sqrt (energy π f) * Real.sqrt upper * ∑ j ∈ Finset.range n, |ρ|^j := by
  apply (correlation_stability π hp P hP hB f g ρ n).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _))
    (Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg ρ) j))

end MarkovScattering.ParticleExchangeClass
