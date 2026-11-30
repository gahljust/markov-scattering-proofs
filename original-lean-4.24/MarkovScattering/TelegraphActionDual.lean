import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Free telegraph action

The displacement cumulant and the free velocity cost are convex duals on the
closed unit velocity interval. This calculation provides the action density;
a sample-path large deviation theorem requires separate probabilistic input.
-/

namespace MarkovScattering.Spacetime

noncomputable section

/-- The continuum logarithmic moment growth at tilt `q`. -/
def telegraphHamiltonian (g q : ℝ) : ℝ :=
  Real.sqrt (g ^ 2 + q ^ 2) - g

/-- The free action density for a velocity in the closed unit interval. -/
def telegraphVelocityCost (g v : ℝ) : ℝ :=
  g * (1 - Real.sqrt (1 - v ^ 2))

/-- The free action density bounds the displacement tilt objective. -/
theorem telegraphAction_le (g q v : ℝ) (hv : v ^ 2 ≤ 1) :
    v * q - telegraphHamiltonian g q ≤ telegraphVelocityCost g v := by
  let s := Real.sqrt (1 - v ^ 2)
  let r := Real.sqrt (g ^ 2 + q ^ 2)
  have hs : s ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hv)
  have hr : r ^ 2 = g ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hnorm : (v * q + g * s) ^ 2 + (s * q - v * g) ^ 2 = r ^ 2 := by
    calc
      _ = (v ^ 2 + s ^ 2) * (g ^ 2 + q ^ 2) := by ring
      _ = r ^ 2 := by rw [hs, hr]; ring
  unfold telegraphHamiltonian telegraphVelocityCost
  change v * q - (r - g) ≤ g * (1 - s)
  nlinarith [sq_nonneg (s * q - v * g)]

/-- The interior maximizer is the velocity scaled by `g / sqrt (1 - v²)`. -/
theorem telegraphAction_attains {g v : ℝ} (hg : 0 < g) (hv : v ^ 2 < 1) :
    let q := g * v / Real.sqrt (1 - v ^ 2)
    v * q - telegraphHamiltonian g q = telegraphVelocityCost g v := by
  dsimp
  let s := Real.sqrt (1 - v ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hv)
  have hsq : s ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hv.le)
  have hrad : g ^ 2 + (g * v / s) ^ 2 = (g / s) ^ 2 := by
    field_simp
    linear_combination hsq
  change v * (g * v / s) - (Real.sqrt (g ^ 2 + (g * v / s) ^ 2) - g) =
    g * (1 - s)
  rw [hrad, Real.sqrt_sq (div_pos hg hs).le]
  field_simp
  linear_combination hsq

/-- The action density is the sharp tilt bound, including at unit speed. -/
theorem telegraphAction_isLUB {g v : ℝ} (hg : 0 < g) (hv : v ^ 2 ≤ 1) :
    IsLUB (Set.range fun q : ℝ => v * q - telegraphHamiltonian g q)
      (telegraphVelocityCost g v) := by
  constructor
  · rintro _ ⟨q, rfl⟩
    exact telegraphAction_le g q v hv
  · intro u hu
    rcases hv.lt_or_eq with hv | hv
    · rw [← telegraphAction_attains hg hv]
      exact hu ⟨_, rfl⟩
    · have hcost : telegraphVelocityCost g v = g := by
        simp [telegraphVelocityCost, hv]
      rw [hcost]
      by_contra! h
      let e := g - u
      let t := g ^ 2 / (2 * e)
      have he : 0 < e := sub_pos.mpr h
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have hprod : 2 * e * t = g ^ 2 := by
        dsimp [t]
        field_simp [he.ne']
      have hmul : v * (v * t) = t := by rw [← mul_assoc, ← pow_two, hv, one_mul]
      have hrad : (v * t) ^ 2 = t ^ 2 := by rw [mul_pow, hv, one_mul]
      have hr : Real.sqrt (g ^ 2 + (v * t) ^ 2) < t + e := by
        rw [Real.sqrt_lt (by positivity) (add_nonneg ht he.le), hrad]
        nlinarith [sq_pos_of_pos he]
      have hb : v * (v * t) - telegraphHamiltonian g (v * t) ≤ u :=
        hu ⟨v * t, rfl⟩
      rw [hmul, telegraphHamiltonian] at hb
      dsimp [e] at hr
      linarith

end

end MarkovScattering.Spacetime
