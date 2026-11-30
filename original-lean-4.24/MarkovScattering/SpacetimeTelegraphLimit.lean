import MarkovScattering.SpacetimeCycle
import MarkovScattering.SpacetimeCycleScaling
import Mathlib.Data.Real.Sqrt

/-!
# The positive tilted branch of a persistent cycle

The chain keeps one velocity bit. At each cycle step it flips with probability
p and then moves one site in the new direction. Tilting the actual
transition kernel by signed displacement produces a positive constant-position
eigenfunction. When p=gamma/n and the displacement tilt is q/n, its scaled
energy converges to the telegraph mass shell.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators
open Filter Topology

/-- The persistent walk first updates the velocity bit and then steps. -/
def persistentKernel (n : ℕ) (p : ℝ) (x y : ZMod n × Bool) : ℝ :=
  if y.1 = x.1 + (if y.2 then 1 else -1) then
    if y.2 = x.2 then 1 - p else p
  else 0

theorem persistentKernel_stochastic (n : ℕ) [NeZero n] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ x y, 0 ≤ persistentKernel n p x y) ∧
      ∀ x, ∑ y : ZMod n × Bool, persistentKernel n p x y = 1 := by
  constructor
  · intro x y
    unfold persistentKernel
    by_cases h : y.1 = x.1 + (if y.2 then 1 else -1)
    · rw [if_pos h]
      split <;> linarith only [hp, hp1]
    · rw [if_neg h]
  · rintro ⟨x, v⟩
    classical
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    cases v <;> simp [persistentKernel]

def persistentTiltedKernel (n : ℕ) (p d : ℝ) (x y : ZMod n × Bool) : ℝ :=
  persistentKernel n p x y * Real.exp (if y.2 then d else -d)

def velocityObservable (v : ℝ × ℝ) (bit : Bool) : ℝ :=
  if bit then v.1 else v.2

/-- The actual tilted kernel restricted to observables that depend on velocity. -/
def persistentVelocityBlock (p d : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p) * Real.exp d * v.1 + p * Real.exp (-d) * v.2,
   p * Real.exp d * v.1 + (1 - p) * Real.exp (-d) * v.2)

theorem persistentTiltedKernel_on_velocity (n : ℕ) [NeZero n] (p d : ℝ)
    (v : ℝ × ℝ) (x : ZMod n × Bool) :
    ∑ y : ZMod n × Bool, persistentTiltedKernel n p d x y * velocityObservable v y.2 =
      velocityObservable (persistentVelocityBlock p d v) x.2 := by
  classical
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  obtain ⟨x, bit⟩ := x
  cases bit <;> simp [persistentTiltedKernel, persistentKernel, velocityObservable,
    persistentVelocityBlock, ite_mul]

/-- The positive-eigenfunction branch of the tilted persistent velocity block. -/
def persistentPerronValue (p d : ℝ) : ℝ :=
  (1 - p) * Real.cosh d +
    Real.sqrt (p ^ 2 + ((1 - p) * Real.sinh d) ^ 2)

private theorem persistentVelocityBlock_eigenpair {p : ℝ} (hp : 0 < p) (d : ℝ) :
    ∃ v : ℝ × ℝ, 0 < v.1 ∧ 0 < v.2 ∧
      persistentVelocityBlock p d v =
        (persistentPerronValue p d * v.1, persistentPerronValue p d * v.2) := by
  let a := (1 - p) * Real.exp d
  let b := p * Real.exp (-d)
  let c := p * Real.exp d
  let e := (1 - p) * Real.exp (-d)
  let l := persistentPerronValue p d
  let D := p ^ 2 + ((1 - p) * Real.sinh d) ^ 2
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by dsimp [D]; positivity)
  have ha : l - a = Real.sqrt D - (1 - p) * Real.sinh d := by
    dsimp [l, a, persistentPerronValue, D]
    rw [← Real.cosh_add_sinh]
    ring
  have he : l - e = Real.sqrt D + (1 - p) * Real.sinh d := by
    dsimp [l, e, persistentPerronValue, D]
    rw [← Real.cosh_sub_sinh]
    ring
  have hD : |(1 - p) * Real.sinh d| < Real.sqrt D := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg D), sq_abs, hs]
    dsimp [D]
    nlinarith only [sq_pos_of_pos hp]
  have hpos : 0 < l - a := by
    rw [ha]
    exact sub_pos.mpr ((le_abs_self _).trans_lt hD)
  have hchar : (l - a) * (l - e) = b * c := by
    rw [ha, he]
    dsimp [b, c]
    have hexp : Real.exp (-d) * Real.exp d = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp [D] at hs
    linear_combination hs - p ^ 2 * hexp
  refine ⟨(b, l - a), mul_pos hp (Real.exp_pos _), hpos, ?_⟩
  apply Prod.ext
  · change a * b + b * (l - a) = l * b
    ring
  · change c * b + e * (l - a) = l * (l - a)
    linear_combination -hchar

/-- A strictly positive eigenfunction of the actual tilted persistent kernel. -/
theorem persistentTiltedKernel_positive_eigenpair (n : ℕ) [NeZero n] {p : ℝ}
    (hp : 0 < p) (d : ℝ) :
    ∃ f : ZMod n × Bool → ℝ, (∀ x, 0 < f x) ∧
      ∀ x, ∑ y : ZMod n × Bool, persistentTiltedKernel n p d x y * f y =
        persistentPerronValue p d * f x := by
  obtain ⟨v, hv₁, hv₂, hblock⟩ := persistentVelocityBlock_eigenpair hp d
  refine ⟨fun x => velocityObservable v x.2, ?_, ?_⟩
  · rintro ⟨x, bit⟩
    cases bit
    · exact hv₂
    · exact hv₁
  · rintro ⟨x, bit⟩
    rw [persistentTiltedKernel_on_velocity, hblock]
    cases bit <;> rfl

/-- With n steps per physical time unit, add back the rest flip rate. -/
def persistentScaledEnergy (n : ℕ) (γ q : ℝ) : ℝ :=
  (n : ℝ) * (persistentPerronValue (γ / (n : ℝ)) (q / (n : ℝ)) - 1) + γ

private theorem persistentScaledEnergy_eq {n : ℕ} (hn : 0 < n) (γ q : ℝ) :
    persistentScaledEnergy n γ q =
      (1 - γ / (n : ℝ)) * ((n : ℝ) * (Real.cosh (q / (n : ℝ)) - 1)) +
        Real.sqrt (γ ^ 2 + ((1 - γ / (n : ℝ)) * ((n : ℝ) * Real.sinh (q / (n : ℝ)))) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let p := γ / (n : ℝ)
  let d := q / (n : ℝ)
  let D := p ^ 2 + ((1 - p) * Real.sinh d) ^ 2
  have hs := Real.sqrt_mul (sq_nonneg (n : ℝ)) D
  rw [Real.sqrt_sq hn'.le] at hs
  have hdivide : (n : ℝ) * p = γ := by
    dsimp [p]
    field_simp [hn'.ne']
  have hrad : (n : ℝ) ^ 2 * D = γ ^ 2 + ((1 - p) * ((n : ℝ) * Real.sinh d)) ^ 2 := by
    rw [← hdivide]
    dsimp [D]
    ring
  change (n : ℝ) * ((1 - p) * Real.cosh d + Real.sqrt D - 1) + γ =
    (1 - p) * ((n : ℝ) * (Real.cosh d - 1)) +
      Real.sqrt (γ ^ 2 + ((1 - p) * ((n : ℝ) * Real.sinh d)) ^ 2)
  rw [← hrad, hs, ← hdivide]
  ring

/-- The real displacement-tilted branch converges to the telegraph energy. -/
theorem persistentScaledEnergy_tendsto (γ q : ℝ) :
    Tendsto (fun N => persistentScaledEnergy (N + 3) γ q) atTop
      (𝓝 (Real.sqrt (γ ^ 2 + q ^ 2))) := by
  let n (N : ℕ) : ℝ := ((N + 3 : ℕ) : ℝ)
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro N
    change (N : ℝ) ≤ ((N + 3 : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right N 3
  have hn' (N : ℕ) : 0 < n N := by
    change (0 : ℝ) < ((N + 3 : ℕ) : ℝ)
    exact_mod_cast (show 0 < N + 3 by omega)
  have hinv := tendsto_inv_atTop_zero.comp hn
  have hγ := (tendsto_const_nhds (x := γ)).mul hinv
  have hstay : Tendsto (fun N => 1 - γ / n N) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hγ
  have hcosh := cycleSites_mul_cosh_sub_one_tendsto hn hn' q
  have hsinh := cycleSites_mul_sinh_tendsto hn hn' q
  have hrad := (tendsto_const_nhds (x := γ ^ 2)).add ((hstay.mul hsinh).pow 2)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hrad
  have h := (hstay.mul hcosh).add hs
  have hpos (N : ℕ) : 0 < N + 3 := by omega
  simpa only [Function.comp_def, n, one_mul, zero_add, persistentScaledEnergy_eq (hpos _)] using h

/-- The limiting positive shell comes from actual stochastic persistent
walks at all sufficiently large sizes and their real tilted eigenpairs. -/
theorem persistentCycle_telegraphMassShell {γ : ℝ} (hγ : 0 < γ) (q : ℝ) :
    ∃ E : ℝ, 0 < E ∧ E ^ 2 - q ^ 2 = γ ^ 2 ∧
      Tendsto (fun N => persistentScaledEnergy (N + 3) γ q) atTop (𝓝 E) ∧
      ∀ᶠ N : ℕ in atTop,
        let n := N + 3
        let p := γ / (n : ℝ)
        let d := q / (n : ℝ)
        letI : NeZero n := ⟨by omega⟩
        (∀ x y, 0 ≤ persistentKernel n p x y) ∧
          (∀ x, ∑ y : ZMod n × Bool, persistentKernel n p x y = 1) ∧
          ∃ f : ZMod n × Bool → ℝ, (∀ x, 0 < f x) ∧
            ∀ x, ∑ y : ZMod n × Bool, persistentTiltedKernel n p d x y * f y =
              persistentPerronValue p d * f x := by
  let E := Real.sqrt (γ ^ 2 + q ^ 2)
  have he : E ^ 2 = γ ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨E, Real.sqrt_pos.2 (by positivity), by linarith only [he],
    persistentScaledEnergy_tendsto γ q, ?_⟩
  have hbound : ∀ᶠ N : ℕ in atTop, γ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop γ
  filter_upwards [hbound] with N hN
  dsimp only
  let n := N + 3
  letI : NeZero n := ⟨by dsimp [n]; omega⟩
  have hn' : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hp : 0 < γ / (n : ℝ) := div_pos hγ hn'
  have hp1 : γ / (n : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hn', one_mul]
    dsimp [n]
    push_cast
    linarith only [hN]
  have hk := persistentKernel_stochastic n hp.le hp1
  exact ⟨hk.1, hk.2, persistentTiltedKernel_positive_eigenpair n hp _⟩

end

end MarkovScattering.Spacetime
