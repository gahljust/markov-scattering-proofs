import MarkovScattering.FirstReturn

/-!
# The three-state chain of massless Møller scattering

For reals `y1, y2` with `C = y1 + y2 ≠ 0`, the three-state kernel `Q y1 y2` on the empty
state and the two words has rows summing to one, and is a stochastic matrix exactly when
`y1 * y2 ≥ 0`. For `y1 * y2 > 0` the law `(1, C/y1, C/y2)/T` with `T = 1 + C^2/(y1 y2)` is
stationary and reversible, the return odds are `T - 1 = C (1/y1 + 1/y2) = r + 2 + 1/r` with
`r = y1/y2`, the law conditioned off the empty state is `(y2/C, y1/C)`, and the expected
first-return time to the empty state is `T`. For four-leg kinematics `s + t + u = 0` with
`t, u < 0`, the kernel `Q (-t) (-u)` is stochastic with `C = s` and `T - 1 = s^2/(t u)`.
-/

namespace MarkovScattering.MollerChain

open MarkovScattering.FiniteReturn

/-- The empty state and the two words. -/
inductive State
  | empty
  | word1
  | word2
  deriving DecidableEq

instance : Fintype State :=
  ⟨{State.empty, State.word1, State.word2}, fun x => by cases x <;> simp⟩

open State

/-- The kernel of Definition 1: `empty → word i` has mass `1/2`, `word i → empty` has mass
`y_i/(2C)`, `word i → word i` has the rest, every other entry is `0`. -/
noncomputable def Q (y1 y2 : ℝ) : State → State → ℝ
  | empty, word1 => 1 / 2
  | empty, word2 => 1 / 2
  | word1, empty => y1 / (2 * (y1 + y2))
  | word2, empty => y2 / (2 * (y1 + y2))
  | word1, word1 => 1 - y1 / (2 * (y1 + y2))
  | word2, word2 => 1 - y2 / (2 * (y1 + y2))
  | _, _ => 0

/-- Weights `(1, C/y1, C/y2)` of the stationary law before normalization. -/
noncomputable def weight (y1 y2 : ℝ) : State → ℝ
  | empty => 1
  | word1 => (y1 + y2) / y1
  | word2 => (y1 + y2) / y2

/-- The normalizing constant `T = 1 + C^2/(y1 y2)`. -/
noncomputable def T (y1 y2 : ℝ) : ℝ := 1 + (y1 + y2) ^ 2 / (y1 * y2)

/-- The stationary law `(1, C/y1, C/y2)/T`. -/
noncomputable def mu (y1 y2 : ℝ) (x : State) : ℝ := weight y1 y2 x / T y1 y2

theorem sum_state (f : State → ℝ) : ∑ x, f x = f empty + f word1 + f word2 := by
  have : (Finset.univ : Finset State) = {empty, word1, word2} := by
    ext x; cases x <;> simp
  rw [this]; simp [add_assoc]

/-- Definition 1: for `C ≠ 0` every row of `Q` sums to `1`. -/
theorem rowSum (y1 y2 : ℝ) (_h : y1 + y2 ≠ 0) (x : State) : ∑ y, Q y1 y2 x y = 1 := by
  rw [sum_state]; cases x <;> simp [Q]
  ring

private theorem ratio_eq (y1 y2 : ℝ) (h : y1 + y2 ≠ 0) :
    y1 / (y1 + y2) = (y1 * (y1 + y2)) / (y1 + y2) ^ 2 := by
  field_simp

/-- Theorem 1(a): for `C ≠ 0`, all entries of `Q` are nonnegative iff `y1 * y2 ≥ 0`. -/
theorem nonneg_iff (y1 y2 : ℝ) (h : y1 + y2 ≠ 0) :
    (∀ x y, 0 ≤ Q y1 y2 x y) ↔ 0 ≤ y1 * y2 := by
  have hC : 0 < (y1 + y2) ^ 2 := by positivity
  have e1 : y1 / (y1 + y2) = (y1 * (y1 + y2)) / (y1 + y2) ^ 2 := ratio_eq y1 y2 h
  have e2 : y2 / (y1 + y2) = (y2 * (y1 + y2)) / (y1 + y2) ^ 2 := by
    have := ratio_eq y2 y1 (by rwa [add_comm])
    rwa [add_comm y2 y1] at this
  constructor
  · intro H
    have a1 := H word1 empty
    have a2 := H word2 empty
    simp only [Q] at a1 a2
    have b1 : 0 ≤ y1 / (y1 + y2) := by
      have : y1 / (2 * (y1 + y2)) = (y1 / (y1 + y2)) / 2 := by field_simp
      linarith
    have b2 : 0 ≤ y2 / (y1 + y2) := by
      have : y2 / (2 * (y1 + y2)) = (y2 / (y1 + y2)) / 2 := by field_simp
      linarith
    have : y1 * y2 = (y1 / (y1 + y2)) * (y2 / (y1 + y2)) * (y1 + y2) ^ 2 := by
      field_simp
    rw [this]; positivity
  · intro hy x y
    have n1 : 0 ≤ y1 / (y1 + y2) := by
      rw [e1]; apply div_nonneg _ hC.le; nlinarith
    have n2 : 0 ≤ y2 / (y1 + y2) := by
      rw [e2]; apply div_nonneg _ hC.le; nlinarith
    have s : y1 / (y1 + y2) + y2 / (y1 + y2) = 1 := by field_simp
    have f1 : y1 / (2 * (y1 + y2)) = (y1 / (y1 + y2)) / 2 := by field_simp
    have f2 : y2 / (2 * (y1 + y2)) = (y2 / (y1 + y2)) / 2 := by field_simp
    cases x <;> cases y <;> simp only [Q, f1, f2]
    <;> linarith

private theorem pos_facts (y1 y2 : ℝ) (h : 0 < y1 * y2) :
    y1 ≠ 0 ∧ y2 ≠ 0 ∧ y1 + y2 ≠ 0 ∧ 0 < y1 / (y1 + y2) ∧ 0 < y2 / (y1 + y2) := by
  have h1 : y1 ≠ 0 := fun e => by simp [e] at h
  have h2 : y2 ≠ 0 := fun e => by simp [e] at h
  have hC : y1 + y2 ≠ 0 := by
    intro e
    have : y2 = -y1 := by linarith
    subst this; nlinarith [sq_nonneg y1]
  have hC2 : 0 < (y1 + y2) ^ 2 := by positivity
  refine ⟨h1, h2, hC, ?_, ?_⟩
  · rw [ratio_eq y1 y2 hC]; apply div_pos _ hC2; nlinarith
  · have := ratio_eq y2 y1 (by rwa [add_comm])
    rw [add_comm y2 y1] at this
    rw [this]; apply div_pos _ hC2; nlinarith

private theorem T_pos (y1 y2 : ℝ) (h : 0 < y1 * y2) : 0 < T y1 y2 := by
  unfold T; positivity

/-- Theorem 1(b): the law `(1, C/y1, C/y2)/T` sums to `1`. -/
theorem mu_sum (y1 y2 : ℝ) (h : 0 < y1 * y2) : ∑ x, mu y1 y2 x = 1 := by
  obtain ⟨h1, h2, hC, -, -⟩ := pos_facts y1 y2 h
  have hT := (T_pos y1 y2 h).ne'
  rw [sum_state]
  simp only [mu, weight, ← add_div]
  rw [div_eq_one_iff_eq hT]
  unfold T; field_simp; ring

/-- Detailed balance of the unnormalized weights. -/
theorem weight_balance (y1 y2 : ℝ) (h : 0 < y1 * y2) (x y : State) :
    weight y1 y2 x * Q y1 y2 x y = weight y1 y2 y * Q y1 y2 y x := by
  obtain ⟨h1, h2, hC, -, -⟩ := pos_facts y1 y2 h
  cases x <;> cases y <;> simp [weight, Q] <;> field_simp

/-- Theorem 1(b): detailed balance for `mu`. -/
theorem mu_balance (y1 y2 : ℝ) (h : 0 < y1 * y2) (x y : State) :
    mu y1 y2 x * Q y1 y2 x y = mu y1 y2 y * Q y1 y2 y x := by
  unfold mu
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, weight_balance y1 y2 h x y]

/-- Theorem 1(b): the weights are stationary for `Q`. -/
theorem weight_stationary (y1 y2 : ℝ) (h : 0 < y1 * y2) (y : State) :
    ∑ x, weight y1 y2 x * Q y1 y2 x y = weight y1 y2 y := by
  obtain ⟨-, -, hC, -, -⟩ := pos_facts y1 y2 h
  simp_rw [weight_balance y1 y2 h _ y]
  rw [← Finset.mul_sum, rowSum y1 y2 hC y, mul_one]

/-- Theorem 1(b): `mu` is stationary for `Q`. -/
theorem mu_stationary (y1 y2 : ℝ) (h : 0 < y1 * y2) (y : State) :
    ∑ x, mu y1 y2 x * Q y1 y2 x y = mu y1 y2 y := by
  have : ∀ x, mu y1 y2 x * Q y1 y2 x y = (weight y1 y2 x * Q y1 y2 x y) * (T y1 y2)⁻¹ := by
    intro x; unfold mu; ring
  simp_rw [this]
  rw [← Finset.sum_mul, weight_stationary y1 y2 h]; unfold mu; ring

/-- Theorem 1(b): the return odds `T - 1 = C (1/y1 + 1/y2)`. -/
theorem T_sub_one (y1 y2 : ℝ) (h : 0 < y1 * y2) :
    T y1 y2 - 1 = (y1 + y2) * (1 / y1 + 1 / y2) := by
  obtain ⟨h1, h2, -, -, -⟩ := pos_facts y1 y2 h
  unfold T; field_simp; ring

/-- Theorem 1(b): `T - 1 = r + 2 + 1/r` with `r = y1/y2`. -/
theorem T_sub_one_eq_ratio (y1 y2 : ℝ) (h : 0 < y1 * y2) :
    T y1 y2 - 1 = y1 / y2 + 2 + 1 / (y1 / y2) := by
  obtain ⟨h1, h2, -, -, -⟩ := pos_facts y1 y2 h
  unfold T; field_simp; ring

/-- Theorem 1(b): conditioned off the empty state, the law is `(y2/C, y1/C)`. -/
theorem mu_conditioned (y1 y2 : ℝ) (h : 0 < y1 * y2) :
    mu y1 y2 word1 / (mu y1 y2 word1 + mu y1 y2 word2) = y2 / (y1 + y2) ∧
    mu y1 y2 word2 / (mu y1 y2 word1 + mu y1 y2 word2) = y1 / (y1 + y2) := by
  obtain ⟨h1, h2, hC, -, -⟩ := pos_facts y1 y2 h
  have hT := (T_pos y1 y2 h).ne'
  unfold mu weight
  rw [← add_div, div_div_div_cancel_right₀ hT, div_div_div_cancel_right₀ hT]
  have hs : y1 * (y1 + y2)⁻¹ + y2 * (y1 + y2)⁻¹ = 1 := by
    rw [← add_mul]; exact mul_inv_cancel₀ hC
  constructor <;> field_simp <;> first | exact hs | (rw [add_comm y2 y1]; exact div_self hC)

/-- The physical point: for `s + t + u = 0` with `t, u < 0`, the kernel `Q (-t) (-u)` has
`C = s`, is stochastic, and `T - 1 = s^2/(t u)`. -/
theorem physical (s t u : ℝ) (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    (-t) + (-u) = s ∧ (∀ x y, 0 ≤ Q (-t) (-u) x y) ∧ (∀ x, ∑ y, Q (-t) (-u) x y = 1) ∧
      T (-t) (-u) - 1 = s ^ 2 / (t * u) := by
  have hC : (-t) + (-u) = s := by linarith
  have hp : 0 < (-t) * (-u) := by nlinarith
  refine ⟨hC, ?_, ?_, ?_⟩
  · exact (nonneg_iff _ _ (by rw [hC]; linarith)).2 hp.le
  · exact rowSum _ _ (by rw [hC]; linarith)
  · subst hC; simp only [T]; ring

/-- The chain `Q y1 y2` rooted at the empty state, for `y1 * y2 > 0`. -/
noncomputable def rooted (y1 y2 : ℝ) (h : 0 < y1 * y2) : RootedChain State where
  P := Q y1 y2
  mass := weight y1 y2
  root := empty
  nonneg := (nonneg_iff y1 y2 (pos_facts y1 y2 h).2.2.1).2 h.le
  rowSum := rowSum y1 y2 (pos_facts y1 y2 h).2.2.1
  positive := by
    obtain ⟨-, -, hC, a, b⟩ := pos_facts y1 y2 h
    intro x
    cases x
    · simp [weight]
    · have : 0 < (y1 + y2) / y1 := by
        have : (y1 + y2) / y1 = 1 / (y1 / (y1 + y2)) := by field_simp
        rw [this]; positivity
      simpa [weight] using this
    · have : 0 < (y1 + y2) / y2 := by
        have : (y1 + y2) / y2 = 1 / (y2 / (y1 + y2)) := by field_simp
        rw [this]; positivity
      simpa [weight] using this
  stationary := weight_stationary y1 y2 h
  toRoot := by
    obtain ⟨-, -, hC, a, b⟩ := pos_facts y1 y2 h
    intro x
    cases x
    · exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      simp only [Q]
      have : y1 / (2 * (y1 + y2)) = (y1 / (y1 + y2)) / 2 := by field_simp
      rw [this]; positivity
    · apply Relation.ReflTransGen.single
      simp only [Q]
      have : y2 / (2 * (y1 + y2)) = (y2 / (y1 + y2)) / 2 := by field_simp
      rw [this]; positivity

/-- Theorem 1(b): for `y1 * y2 > 0` the expected first-return time of `Q y1 y2` to the empty
state is `T = 1 + C^2/(y1 y2)`. -/
theorem expectedFirstReturn_empty (y1 y2 : ℝ) (h : 0 < y1 * y2) :
    expectedFirstReturn (Q y1 y2) empty = T y1 y2 := by
  obtain ⟨h1, h2, -, -, -⟩ := pos_facts y1 y2 h
  have := (rooted y1 y2 h).expectedFirstReturn_eq
  simp only [rooted] at this
  rw [this, sum_state]
  simp only [weight, div_one]
  unfold T; field_simp; ring

end MarkovScattering.MollerChain
