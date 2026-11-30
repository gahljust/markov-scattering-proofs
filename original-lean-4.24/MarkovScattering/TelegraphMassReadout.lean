import MarkovScattering.SpacetimeTelegraphLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MarkovScattering.Spacetime
open Filter Topology
noncomputable section

/-- Direct growth of the displacement-tilted walk with no rest offset. -/
def rawGrowth (n : ℕ) (γ q : ℝ) : ℝ :=
  n * (persistentPerronValue (γ / n) (q / n) - 1)

theorem rawGrowth_limit (γ q : ℝ) :
    Tendsto (fun N => rawGrowth (N+3) γ q) atTop
      (𝓝 (Real.sqrt (γ^2 + q^2) - γ)) := by
  simpa [persistentScaledEnergy, rawGrowth] using
    (persistentScaledEnergy_tendsto γ q).sub (tendsto_const_nhds (x := γ))

/-- One positive measured growth r at tilt q fixes the switching coefficient. -/
theorem recover_from_growth {γ q r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun N => rawGrowth (N+3) γ q) atTop (𝓝 r)) :
    γ = (q^2-r^2)/(2*r) := by
  have he := tendsto_nhds_unique h (rawGrowth_limit γ q)
  have hs := Real.sq_sqrt (show 0 ≤ γ^2+q^2 by positivity)
  have ht : Real.sqrt (γ^2+q^2) = r+γ := by linarith
  rw [ht] at hs
  apply (eq_div_iff (by positivity)).2
  nlinarith

/-- A reading at one tilt predicts the raw growth at every other tilt. -/
theorem predict_other_tilt {γ q r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun N => rawGrowth (N+3) γ q) atTop (𝓝 r)) (s : ℝ) :
    let m := (q^2-r^2)/(2*r)
    Tendsto (fun N => rawGrowth (N+3) γ s) atTop (𝓝 (Real.sqrt (m^2+s^2)-m)) := by
  dsimp only
  rw [← recover_from_growth hr h]
  exact rawGrowth_limit γ s

/-- An independent fair bit doubles the states. Ignoring it preserves the
action of every tilted transition on observables of the original states. -/
theorem fair_bit_step {X : Type*} [Fintype X] (K : X → X → ℝ) (f : X → ℝ)
    (x : X × Bool) :
    (∑ y : X × Bool, (K x.1 y.1 / 2) * f y.1) = ∑ y, K x.1 y * f y := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.sum_bool]
  ring

/-- Row entropy in nats increases by log 2 under that very refinement. -/
theorem fair_bit_entropy {X : Type*} [Fintype X] (p : X → ℝ)
    (hp : ∑ x, p x = 1) :
    (∑ y : X × Bool, -(p y.1 / 2) * Real.log (p y.1 / 2)) =
      (∑ x, -p x * Real.log (p x)) + Real.log 2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, (-p x * Real.log (p x) + p x * Real.log 2) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_bool]
      by_cases h : p x = 0
      · simp [h]
      · rw [Real.log_div h (by norm_num : (2 : ℝ) ≠ 0)]
        ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

end
end MarkovScattering.Spacetime
