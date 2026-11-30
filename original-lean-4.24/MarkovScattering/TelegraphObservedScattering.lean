import MarkovScattering.TelegraphMassReadout
import MarkovScattering.TelegraphInterface

/-! A free displacement reading and a two-turn cyclic mark determine the
reflection of the transparent mass-phase interface at every positive momentum. -/

namespace MarkovScattering.Spacetime
noncomputable section
open Filter Topology

/-- A right-side forward turn and a left-side backward turn close the path. -/
theorem measured_two_turn_phase (left right : ℂ) :
    (-Complex.I * right) * (-Complex.I * star left) = -(right * star left) := by
  calc
    _ = Complex.I ^ 2 * (right * star left) := by ring
    _ = _ := by rw [Complex.I_sq, neg_one_mul]

/-- The right-hand side uses the two observations and the chosen test
momentum only. The interface is specified by the matching of TelegraphInterface. -/
theorem telegraph_reflection_from_two_observations {g u r k : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hr : 0 < r)
    (growth : Tendsto (fun N => rawGrowth (N+3) g u) atTop (𝓝 r))
    {left right W : ℂ} (hl : Complex.normSq left = 1) (hR : Complex.normSq right = 1)
    (closed : W = (-Complex.I * right) * (-Complex.I * star left)) :
    let m := (u ^ 2 - r ^ 2) / (2 * r)
    Complex.normSq (telegraphInterfaceReflection (g / (Real.sqrt (k^2 + g^2) + k))
      (right * star left)) = m^2 * (1 + W.re) / (2*k^2 + m^2*(1 + W.re)) := by
  dsimp only
  rw [← recover_from_growth hr growth, closed, measured_two_turn_phase]
  apply telegraphInterface_massShell_reflectivity hg hk (Real.sqrt_pos.2 (by positivity))
    (Real.sq_sqrt (by positivity))
  change Complex.normSq (right * (starRingEnd ℂ) left) = 1
  rw [Complex.normSq_mul, Complex.normSq_conj, hR, hl, one_mul]

end
end MarkovScattering.Spacetime
