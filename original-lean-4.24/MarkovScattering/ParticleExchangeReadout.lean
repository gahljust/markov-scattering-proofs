import MarkovScattering.ParticlePhotonPole
import Mathlib.Analysis.SpecificLimits.Normed

/-! The free transverse photon resolvent and its static calibration come
from two-point observations of the same four-state Markov chain. -/

namespace MarkovScattering.ParticleExchange
open ParticlePhoton
open scoped BigOperators
noncomputable section

/-- Stationary temporal covariance of the first observed transverse coordinate. -/
def measuredMoment (δ ν : ℝ) (n : ℕ) : ℝ :=
  (1/4 : ℝ) * ∑ s, transverseCoordinate 0 s *
    transverseEvolution (maxwellRho δ ν) n (transverseCoordinate 0) s

theorem measuredMoment_eq (δ ν : ℝ) (n : ℕ) :
    measuredMoment δ ν n = maxwellRho δ ν ^ n := by
  simpa [measuredMoment] using transverse_correlation (maxwellRho δ ν) n 0 0

/-- Equal-time normalization of the lattice Maxwell Green function. It
sets the unit impulse to one in the discrete Maxwell equation. -/
def impulseScale (δ ρ : ℝ) : ℝ := δ^2 / (ρ⁻¹-ρ)

/-- Rational continuation of the bilateral time covariance, with one
copy of the zero-lag observation. Its argument is z + 1/z. -/
def transferReading (δ ρ u : ℝ) : ℝ :=
  impulseScale δ ρ * ((1-ρ^2)/(1-ρ*u+ρ^2))

theorem impulse_jump {δ ρ : ℝ} (hδ : δ ≠ 0)
    (hgap : ρ⁻¹-ρ ≠ 0) :
    ((ρ+ρ⁻¹) * impulseScale δ ρ - 2 * (ρ * impulseScale δ ρ)) / δ^2 = 1 := by
  rw [show (ρ+ρ⁻¹)*impulseScale δ ρ-2*(ρ*impulseScale δ ρ) =
    (ρ⁻¹-ρ)*impulseScale δ ρ by ring]
  simpa [impulseScale, mul_div_cancel₀ _ hgap] using div_self (pow_ne_zero 2 hδ)

private theorem gap_ne {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1) : ρ⁻¹-ρ ≠ 0 := by
  have hi : 1 < ρ⁻¹ := (one_lt_inv₀ hp).mpr hl
  linarith

theorem measured_impulse (δ ν : ℝ) (hδ : 0 < δ) (hν : 0 < ν) :
    let ρ := maxwellRho δ ν
    ((ρ+ρ⁻¹) * impulseScale δ ρ - 2 * (ρ * impulseScale δ ρ)) / δ^2 = 1 :=
  impulse_jump hδ.ne' (gap_ne (maxwellRho_pos _ _) (maxwellRho_lt_one hδ hν))

/-- In the convergence strip the rational expression equals actual
measured sums, with both directions in time represented separately. -/
theorem bilateral_reading (δ ν z : ℝ)
    (hz : z ≠ 0) (hf : ‖maxwellRho δ ν * z‖ < 1)
    (hb : ‖maxwellRho δ ν * z⁻¹‖ < 1) :
    let ρ := maxwellRho δ ν
    impulseScale δ ρ *
      ((∑' n : ℕ, measuredMoment δ ν n * z^n) +
       (∑' n : ℕ, measuredMoment δ ν n * (z⁻¹)^n) - 1) =
      transferReading δ ρ (z+z⁻¹) := by
  dsimp only
  simp_rw [measuredMoment_eq, ← mul_pow]
  rw [tsum_geometric_of_norm_lt_one hf, tsum_geometric_of_norm_lt_one hb]
  have hn (x : ℝ) (h : ‖x‖ < 1) : 1-x ≠ 0 := by
    intro he
    have : x = 1 := by linarith
    simp [this] at h
  let ρ := maxwellRho δ ν
  have hprod : 1-ρ*(z+z⁻¹)+ρ^2 = (1-ρ*z)*(1-ρ*z⁻¹) := by
    field_simp
    ring
  change impulseScale δ ρ * _ = impulseScale δ ρ * _
  congr 1
  change (1-ρ*z)⁻¹ + (1-ρ*z⁻¹)⁻¹ - 1 = (1-ρ^2)/(1-ρ*(z+z⁻¹)+ρ^2)
  rw [hprod]
  have sum_inv (a b : ℝ) (ha : a ≠ 0) (hb' : b ≠ 0) :
      a⁻¹+b⁻¹-1 = (a+b-a*b)/(a*b) := by field_simp; ring
  rw [sum_inv _ _ (hn _ hf) (hn _ hb)]
  congr 1
  field_simp
  ring

/-- Exact regular transfer expressed in calibrated lattice energy ω,
whose Laurent variable obeys z + z⁻¹ = 2 + δ²ω². This includes the
rational continuation outside the convergence strip. -/
theorem measured_transfer (δ ν ω : ℝ) (hδ : 0 < δ) (hν : 0 < ν)
    (hreg : ν^2-ω^2 ≠ 0) :
    transferReading δ (maxwellRho δ ν) (2+δ^2*ω^2) = (ν^2-ω^2)⁻¹ := by
  let ρ := maxwellRho δ ν
  have hp : 0 < ρ := maxwellRho_pos _ _
  have hl : ρ < 1 := maxwellRho_lt_one hδ hν
  have hr : ρ+ρ⁻¹ = 2+δ^2*ν^2 := maxwellRho_recurrence _ _
  have he : 1-ρ*(2+δ^2*ω^2)+ρ^2 = ρ*δ^2*(ν^2-ω^2) := by
    field_simp at hr
    linear_combination hr
  change δ^2/(ρ⁻¹-ρ)*((1-ρ^2)/(1-ρ*(2+δ^2*ω^2)+ρ^2)) = _
  rw [he]
  have hn : 1-ρ^2 ≠ 0 := by nlinarith [mul_pos hp (sub_pos.mpr hl)]
  field_simp [hn]

/-- Static susceptibility also has an ordinary convergent path sum. -/
theorem static_measured (δ ν : ℝ) (hδ : 0 < δ) (hν : 0 < ν) :
    impulseScale δ (maxwellRho δ ν) * (2*(∑' n : ℕ, measuredMoment δ ν n)-1)
      = (ν^2)⁻¹ := by
  have hc : ‖maxwellRho δ ν‖ < 1 := by
    simpa [Real.norm_eq_abs,abs_of_pos (maxwellRho_pos δ ν)] using maxwellRho_lt_one hδ hν
  have h := bilateral_reading δ ν 1 one_ne_zero (by simpa using hc) (by simpa using hc)
  have ht := measured_transfer δ ν 0 hδ hν (by simpa using (pow_ne_zero 2 hν.ne'))
  simp only [inv_one, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero] at h ht
  rw [two_mul]
  exact h.trans (by norm_num at ht ⊢; exact ht)

end
end MarkovScattering.ParticleExchange
