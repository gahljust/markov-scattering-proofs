import MarkovScattering.SpacetimeReflectionCycle
import MarkovScattering.SpacetimeCycleScaling

/-!
# Weak-bias diffusion of the ordinary cycle

The unreflected cycle has a different continuum scaling. Its actual Fourier
modes, under the same inverse-site bias, give the Fourier symbol of Brownian
diffusion with drift when the generator is accelerated by the square of the
site count.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open Filter Topology

/-- The standard character at integer frequency k on the n-site cycle. -/
def cycleFourierWave (n : ℕ) [NeZero n] (k : ℤ) (x : ZMod n) : ℂ :=
  ZMod.stdAddChar ((k : ZMod n) * x)

def cycleFourierMomentum (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ)

def cycleFourierValue (η a : ℝ) : ℂ :=
  (Real.cos a : ℂ) + (Real.tanh η * Real.sin a : ℝ) * Complex.I

private theorem cycleFourierCoefficient (η a : ℝ) :
    (cycleForward η : ℂ) * reflectionPhase a +
      (cycleBackward η : ℂ) * reflectionPhase (-a) = cycleFourierValue η a := by
  have hsum : (cycleForward η : ℂ) + (cycleBackward η : ℂ) = 1 := by
    exact_mod_cast cycleForward_add_backward η
  have hdiff : (cycleForward η : ℂ) - (cycleBackward η : ℂ) = (Real.tanh η : ℂ) := by
    exact_mod_cast cycleForward_sub_backward η
  simp only [reflectionPhase, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cycleFourierValue,
    Complex.ofReal_mul]
  linear_combination (Real.cos a : ℂ) * hsum + (Real.sin a : ℂ) * Complex.I * hdiff

/-- The original finite kernel has the ordinary Fourier symbol on each mode. -/
theorem complexCycleOperator_on_wave (n : ℕ) [NeZero n] (η : ℝ) (k : ℤ) (x : ZMod n) :
    complexCycleOperator n η (cycleFourierWave n k) x =
      cycleFourierValue η (cycleFourierMomentum k / (n : ℝ)) * cycleFourierWave n k x := by
  let a := cycleFourierMomentum k / (n : ℝ)
  have ha : 2 * reflectionHalfAngle n k = a := by
    unfold a reflectionHalfAngle cycleFourierMomentum
    ring
  have haneg : 2 * reflectionHalfAngle n (-k) = -a := by
    unfold a reflectionHalfAngle cycleFourierMomentum
    push_cast
    ring
  rw [complexCycleOperator_apply]
  simp only [cycleFourierWave, mul_add, mul_neg, mul_one, sub_eq_add_neg,
    AddChar.map_add_eq_mul]
  rw [reflectionChar_coeff n k, ← Int.cast_neg, reflectionChar_coeff n (-k), ha, haneg]
  change _ = cycleFourierValue η a * _
  rw [← cycleFourierCoefficient η a]
  ring

/-- The exact mode eigenvalue of n²(P-I), the weak-bias generator. -/
def cycleDiffusiveLevel (n : ℕ) (β : ℝ) (k : ℤ) : ℂ :=
  (n : ℂ) ^ 2 * (cycleFourierValue (β / (n : ℝ)) (cycleFourierMomentum k / (n : ℝ)) - 1)

theorem cycleDiffusiveLevel_on_wave (n : ℕ) [NeZero n] (β : ℝ) (k : ℤ) (x : ZMod n) :
    (n : ℂ) ^ 2 *
      (complexCycleOperator n (β / (n : ℝ)) (cycleFourierWave n k) x - cycleFourierWave n k x) =
      cycleDiffusiveLevel n β k * cycleFourierWave n k x := by
  rw [complexCycleOperator_on_wave, cycleDiffusiveLevel]
  ring

private theorem cycleDiffusiveLevel_eq (n : ℕ) (β : ℝ) (k : ℤ) :
    cycleDiffusiveLevel n β k =
      ((-2 * ((n : ℝ) * Real.sin ((cycleFourierMomentum k / 2) / (n : ℝ))) ^ 2 : ℝ) : ℂ) +
      (((n : ℝ) * Real.tanh (β / (n : ℝ)) *
        ((n : ℝ) * Real.sin (cycleFourierMomentum k / (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
  let t := cycleFourierMomentum k / (n : ℝ)
  have htheta : t = 2 * ((cycleFourierMomentum k / 2) / (n : ℝ)) := by
    dsimp [t]
    ring
  have hcos : Real.cos t - 1 = -2 * Real.sin ((cycleFourierMomentum k / 2) / (n : ℝ)) ^ 2 := by
    rw [htheta, Real.cos_two_mul]
    have h := Real.sin_sq_add_cos_sq ((cycleFourierMomentum k / 2) / (n : ℝ))
    nlinarith only [h]
  unfold cycleDiffusiveLevel cycleFourierValue
  change (n : ℂ) ^ 2 *
    ((Real.cos t : ℂ) + (↑(Real.tanh (β / (n : ℝ)) * Real.sin t) : ℂ) * Complex.I - 1) = _
  have hc : (Real.cos t : ℂ) - 1 =
      -2 * (Real.sin ((cycleFourierMomentum k / 2) / (n : ℝ)) : ℂ) ^ 2 := by exact_mod_cast hcos
  push_cast only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  linear_combination (n : ℂ) ^ 2 * hc

/-- Along all sizes n=N+3, each fixed mode of the accelerated ordinary cycle
converges to the diffusion-with-drift generator symbol. -/
theorem cycleDiffusiveLevel_tendsto (β : ℝ) (k : ℤ) :
    Tendsto (fun N => cycleDiffusiveLevel (N + 3) β k) atTop
      (𝓝 ((-(cycleFourierMomentum k ^ 2) / 2 : ℝ) +
        (β * cycleFourierMomentum k : ℝ) * Complex.I)) := by
  let n (N : ℕ) : ℝ := ((N + 3 : ℕ) : ℝ)
  let p := cycleFourierMomentum k
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro N
    change (N : ℝ) ≤ ((N + 3 : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right N 3
  have hpos (N : ℕ) : 0 < n N := by
    change (0 : ℝ) < ((N + 3 : ℕ) : ℝ)
    exact_mod_cast (show 0 < N + 3 by omega)
  have hsinhalf := cycleSites_mul_sin_tendsto hn hpos (p / 2)
  have hsin := cycleSites_mul_sin_tendsto hn hpos p
  have htanh := cycleSites_mul_tanh_tendsto hn hpos β
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (-2 : ℝ))).mul (hsinhalf.pow 2))
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp (htanh.mul hsin)
  have hsum := hr.add (hi.mul (tendsto_const_nhds (x := Complex.I)))
  have htarget : (-2 : ℝ) * (p / 2) ^ 2 = -(p ^ 2) / 2 := by ring
  rw [htarget] at hsum
  simpa only [cycleDiffusiveLevel_eq, n, p, Function.comp_def] using hsum

end

end MarkovScattering.Spacetime
