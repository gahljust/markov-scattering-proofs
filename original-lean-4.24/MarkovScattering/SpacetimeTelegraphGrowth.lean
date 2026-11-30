import MarkovScattering.SpacetimeTelegraphLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Long-time displacement moments of the persistent cycle

The tilted transfer operator accumulates the exponential of the signed
displacement along every path. Its strictly positive eigenfunction bounds
ordinary displacement moments above and below by constant multiples of the
same spectral exponential. The rescaled logarithmic growth converges to the
telegraph cumulant exponent, including zero tilt.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators
open Filter Topology

/-- The signed-displacement exponential moment, summed over paths of k steps. -/
def persistentTiltedMoment (n : ℕ) [NeZero n] (p d : ℝ) :
    ℕ → ZMod n × Bool → ℝ
  | 0, _ => 1
  | k + 1, x => ∑ y, persistentTiltedKernel n p d x y * persistentTiltedMoment n p d k y

private theorem persistentPerronValue_pos {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (d : ℝ) :
    0 < persistentPerronValue p d := by
  unfold persistentPerronValue
  apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp1) (Real.cosh_pos _).le)
  exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _))

theorem persistentTiltedMoment_bounds (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (d : ℝ) (x : ZMod n × Bool) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ k,
      l * persistentPerronValue p d ^ k ≤ persistentTiltedMoment n p d k x ∧
        persistentTiltedMoment n p d k x ≤ u * persistentPerronValue p d ^ k := by
  classical
  obtain ⟨h, hh, heigen⟩ := persistentTiltedKernel_positive_eigenpair n hp d
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image Finset.univ h ⟨x, Finset.mem_univ _⟩
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image Finset.univ h ⟨x, Finset.mem_univ _⟩
  let rho := persistentPerronValue p d
  have hK (a b : ZMod n × Bool) : 0 ≤ persistentTiltedKernel n p d a b :=
    mul_nonneg ((persistentKernel_stochastic n hp.le hp1).1 a b) (Real.exp_pos _).le
  have hstep (k : ℕ) (z a : ZMod n × Bool) :
      ∑ y, persistentTiltedKernel n p d a y * (h y / h z * rho ^ k) =
        h a / h z * rho ^ (k + 1) := by
    have hterm (y : ZMod n × Bool) :
        persistentTiltedKernel n p d a y * (h y / h z * rho ^ k) =
          (persistentTiltedKernel n p d a y * h y) * ((h z)⁻¹ * rho ^ k) := by
      rw [div_eq_mul_inv]
      ring
    simp only [hterm, ← Finset.sum_mul, heigen, ← show rho = persistentPerronValue p d by rfl]
    rw [pow_succ, div_eq_mul_inv]
    ring
  have hbounds (k : ℕ) (a : ZMod n × Bool) :
      h a / h hi * rho ^ k ≤ persistentTiltedMoment n p d k a ∧
        persistentTiltedMoment n p d k a ≤ h a / h lo * rho ^ k := by
    induction k generalizing a with
    | zero =>
      simp only [pow_zero, mul_one, persistentTiltedMoment]
      exact ⟨(div_le_one (hh hi)).2 (hhi a (Finset.mem_univ _)),
        (one_le_div (hh lo)).2 (hlo a (Finset.mem_univ _))⟩
    | succ k ih =>
      constructor
      · rw [← hstep k hi a, persistentTiltedMoment]
        exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y).1 (hK a y)
      · rw [← hstep k lo a, persistentTiltedMoment]
        exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y).2 (hK a y)
  exact ⟨h x / h hi, h x / h lo, div_pos (hh _) (hh _), div_pos (hh _) (hh _), fun k => hbounds k x⟩

/-- The Perron value is the long-time growth rate of actual displacement moments. -/
theorem persistentTiltedMoment_logGrowth (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (d : ℝ) (x : ZMod n × Bool) :
    Tendsto (fun k => Real.log (persistentTiltedMoment n p d k x) / (k : ℝ)) atTop
      (𝓝 (Real.log (persistentPerronValue p d))) := by
  obtain ⟨l, u, hl, hu, hbounds⟩ := persistentTiltedMoment_bounds n hp hp1 d x
  let rho := persistentPerronValue p d
  have hrho : 0 < rho := persistentPerronValue_pos hp hp1 d
  have hkill (v : ℝ) :
      Tendsto (fun k : ℕ => v / (k : ℝ) + Real.log rho) atTop (𝓝 (Real.log rho)) := by
    have h := (tendsto_const_nhds (x := v)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv, mul_zero, zero_add] using
      h.add (tendsto_const_nhds (x := Real.log rho))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hkill (Real.log l)) (hkill (Real.log u))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h := Real.log_le_log (mul_pos hl (pow_pos hrho k)) (hbounds k).1
    rw [Real.log_mul hl.ne' (pow_ne_zero _ hrho.ne'), Real.log_pow] at h
    rw [le_div_iff₀ hk']
    linarith only [h, div_mul_cancel₀ (Real.log l) hk'.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hM := (mul_pos hl (pow_pos hrho k)).trans_le (hbounds k).1
    have h := Real.log_le_log hM (hbounds k).2
    rw [Real.log_mul hu.ne' (pow_ne_zero _ hrho.ne'), Real.log_pow] at h
    rw [div_le_iff₀ hk']
    linarith only [h, div_mul_cancel₀ (Real.log u) hk'.ne']

/-- The continuum limit of the genuine logarithmic growth rate, shifted by the
rest flip rate, is the same positive mass-shell energy. -/
theorem persistentLogEnergy_tendsto (γ q : ℝ) :
    Tendsto (fun N : ℕ =>
      let n := ((N + 3 : ℕ) : ℝ)
      n * Real.log (persistentPerronValue (γ / n) (q / n)) + γ) atTop
      (𝓝 (Real.sqrt (γ ^ 2 + q ^ 2))) := by
  let n (N : ℕ) : ℝ := ((N + 3 : ℕ) : ℝ)
  let u (N : ℕ) := persistentPerronValue (γ / n N) (q / n N) - 1
  let E := Real.sqrt (γ ^ 2 + q ^ 2)
  have hscale : Tendsto (fun N => n N * u N) atTop (𝓝 (E - γ)) := by
    have h := (persistentScaledEnergy_tendsto γ q).sub (tendsto_const_nhds (x := γ))
    simpa only [persistentScaledEnergy, add_sub_cancel_right, n, u, E] using h
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro N
    change (N : ℝ) ≤ ((N + 3 : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right N 3
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := hscale.mul (tendsto_inv_atTop_zero.comp hn)
    simp only [mul_zero] at h
    apply h.congr
    intro N
    have hn' : n N ≠ 0 := by dsimp [n]; positivity
    simp only [Function.comp_apply]
    field_simp [hn']
  let f (t : ℝ) := Real.log (1 + t)
  have hf : HasDerivAt f 1 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num)
    simpa [f] using h
  let ratio : ℝ → ℝ := Function.update (fun t => (f t - f 0) / (t - 0)) 0 1
  have hratio : Tendsto (fun N => ratio (u N)) atTop (𝓝 1) := by
    have hr := hf.continuousAt_div
    simpa only [ratio, Function.update_self, Function.comp_def] using hr.tendsto.comp hu
  have hlog (t : ℝ) : Real.log (1 + t) = t * ratio t := by
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ratio, Function.update_of_ne ht, sub_zero, f, add_zero, Real.log_one]
      field_simp [ht]
  have h := (hscale.mul hratio).add (tendsto_const_nhds (x := γ))
  simp only [mul_one, sub_add_cancel] at h
  apply h.congr
  intro N
  have heq : (1 + u N) = persistentPerronValue (γ / n N) (q / n N) := by
    dsimp [u]
    ring
  change n N * u N * ratio (u N) + γ =
    n N * Real.log (persistentPerronValue (γ / n N) (q / n N)) + γ
  rw [mul_assoc, ← hlog, heq]

end

end MarkovScattering.Spacetime
