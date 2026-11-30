import MarkovScattering.ParticlePhotonVertex

namespace MarkovScattering.ParticlePhoton
open Spacetime
noncomputable section

/-- The Fourier component averaged over an oriented segment from its start. -/
def segmentAverage (a k : ℝ) (ε : ℂ) : ℂ :=
  ε * (Real.sinc (a*k/2) : ℂ) * reflectionPhase (a*k/2)

/-- The two Bloch hops' derivatives of their oriented phase factors, after
the same compensation as the free nearest-neighbor slope. -/
theorem linkPair_derivative_reduces (a p k q : ℝ) (ε : ℂ) (ha : a ≠ 0) :
    (reflectionPhase (a*p) * (-Complex.I*q*a*segmentAverage a k ε) -
      reflectionPhase (-(a*p)) * (Complex.I*q*a*segmentAverage (-a) k ε)) /
        (2*Complex.I*a) = -(q : ℂ)*ε*(wilsonFactor a p k : ℂ) := by
  let t := a*(p+k/2)
  have h₁ : a*p+a*k/2 = t := by dsimp [t]; ring
  have h₂ : -(a*p)+ -(a*k/2) = -t := by dsimp [t]; ring
  have hs : reflectionPhase t + reflectionPhase (-t) = 2*(Real.cos t : ℂ) := by
    unfold reflectionPhase
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  unfold segmentAverage wilsonFactor midpointFactor
  rw [show -a*k/2 = -(a*k/2) by ring, Real.sinc_neg, Complex.ofReal_mul]
  rw [show a*(p+k/2) = t from rfl]
  apply (div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) haC)).mpr
  calc
    _ = -(q : ℂ)*ε*(Real.sinc (a*k/2) : ℂ)*Complex.I*a *
        (reflectionPhase (a*p)*reflectionPhase (a*k/2) +
         reflectionPhase (-(a*p))*reflectionPhase (-(a*k/2))) := by ring
    _ = _ := by rw [← reflectionPhase_add, ← reflectionPhase_add, h₁, h₂, hs]; ring

end
end MarkovScattering.ParticlePhoton
