import MarkovScattering.ParticleExchangeCalibration

/-! Evaluate the measured exchange directly in arbitrary spatial axes.
The zero-spatial-momentum value is the regular limit on conserved currents. -/

namespace MarkovScattering.ParticleExchange
open ParticlePhoton ParticleSewnLine ParticleDiracLine
noncomputable section

def spacePair (a b : Fin 4 → ℂ) : ℂ := a 1*b 1+a 2*b 2+a 3*b 3

theorem square_space (k : ParticleDiracLine.Momentum) :
    minkowskiSquare k = k 0^2-spacePair k k := by
  unfold minkowskiSquare spacePair
  ring

/-- The spatial projection uses the static reading S. Both T and S
are obtained from the same four-state chain. -/
def spatialReading (T S : ℂ) (k A B : Fin 4 → ℂ) : ℂ :=
  T*(spacePair A B-S*spacePair A k*spacePair B k)-S*A 0*B 0

private theorem covector_space (k A : Fin 4 → ℂ) (h : longitudinal k A = 0) :
    spacePair A k = -(A 0*k 0) := by
  have hsum : A 0*k 0+spacePair A k = 0 := by
    simpa [longitudinal, spacePair, Fin.sum_univ_succ, add_assoc] using h
  linear_combination hsum

private theorem metric_contraction (A B : Fin 4 → ℂ) :
    (∑ i, metricSign i*A i*B i) = A 0*B 0-spacePair A B := by
  simp [metricSign,Fin.sum_univ_succ,spacePair]
  ring

theorem spatial_exchange (ξ : ℂ) (k A B : Fin 4 → ℂ)
    (hk : spacePair k k ≠ 0) (hr : k 0^2-spacePair k k ≠ 0)
    (ha : longitudinal k A = 0) (hb : longitudinal k B = 0) :
    exchange ξ k A B = spatialReading (spacePair k k-k 0^2)⁻¹
      (spacePair k k)⁻¹ k A B := by
  have hr' := sub_ne_zero.mpr (sub_ne_zero.mp hr).symm
  rw [exchange,ha,square_space,metric_contraction,spatialReading,covector_space k A ha,
    covector_space k B hb]
  simp only [mul_zero,zero_mul,zero_div,add_zero]
  field_simp
  ring

/-- Any spatial direction, with the exchange kernel obtained via the
temporal Maxwell observation and its static susceptibility. -/
theorem spatial_exchange_measured (δ ν ω : ℝ) (hδ : 0 < δ) (hν : 0 < ν)
    (hr : ν^2-ω^2 ≠ 0) (ξ : ℂ) (k A B : Fin 4 → ℂ) (hew : k 0 = ω)
    (hspace : spacePair k k = (ν : ℂ)^2)
    (ha : longitudinal k A = 0) (hb : longitudinal k B = 0) :
    exchange ξ k A B = spatialReading
      (transferReading δ (maxwellRho δ ν) (2+δ^2*ω^2) : ℝ)
      (impulseScale δ (maxwellRho δ ν)*(2*(∑' n : ℕ, measuredMoment δ ν n)-1) : ℝ)
      k A B := by
  have hn : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hreg : (ν : ℂ)^2-(ω : ℂ)^2 ≠ 0 := by exact_mod_cast hr
  have hs := spatial_exchange ξ k A B (by rw [hspace]; exact pow_ne_zero _ hn)
    (by rw [hew,hspace]; exact sub_ne_zero.mpr (sub_ne_zero.mp hreg).symm) ha hb
  rw [hspace,hew] at hs
  rw [measured_transfer δ ν ω hδ hν hr,static_measured δ ν hδ hν]
  simpa using hs

theorem rest_exchange (ξ ω : ℂ) (hω : ω ≠ 0) (A B : Fin 4 → ℂ)
    (ha : longitudinal (aligned ω 0) A = 0) (hb : longitudinal (aligned ω 0) B = 0) :
    exchange ξ (aligned ω 0) A B = (-ω^2)⁻¹ * spacePair A B := by
  have hA : A 0 = 0 := by simpa [longitudinal,aligned,Fin.sum_univ_succ,hω] using ha
  rw [exchange,ha,hb,metric_contraction,hA]
  simp [aligned,minkowskiSquare,div_eq_mul_inv,mul_comm]

end
end MarkovScattering.ParticleExchange
