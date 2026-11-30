import MarkovScattering.SpacetimeDiracLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The continuum differential operator of the reflected limit

In the half-cell gauge, the limiting block is the Fourier symbol of an
explicit first-order Dirac differential operator. Integer modes are
periodic, and the half-integer modes are antiperiodic on the unit circle.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators

/-- The continuum Dirac operator in the Fourier gauge of the lattice limit. -/
def continuumDirac (β : ℝ) (f : ℝ → ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  (Complex.I * deriv (fun t => (f t).2) x + (β : ℂ) * Complex.I * (f x).2,
   Complex.I * deriv (fun t => (f t).1) x - (β : ℂ) * Complex.I * (f x).1)

def continuumSpinorWave (p : ℝ) (z : ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  (z.1 * reflectionPhase (p * x), z.2 * reflectionPhase (p * x))

private theorem continuumPhase_deriv (p x : ℝ) :
    HasDerivAt (fun t : ℝ => reflectionPhase (p * t))
      (reflectionPhase (p * x) * ((p : ℂ) * Complex.I)) x := by
  have h := (((hasDerivAt_id (x : ℂ)).const_mul ((p : ℂ) * Complex.I)).cexp).comp_ofReal
  have heq (t : ℝ) : (p : ℂ) * Complex.I * id (t : ℂ) = ((p * t : ℝ) : ℂ) * Complex.I := by
    simp only [id_eq, Complex.ofReal_mul]
    ring
  simpa only [heq, mul_one, reflectionPhase] using h

private theorem continuumSpinorWave_deriv (p x : ℝ) (a : ℂ) :
    HasDerivAt (fun t : ℝ => a * reflectionPhase (p * t))
      (a * (reflectionPhase (p * x) * ((p : ℂ) * Complex.I))) x :=
  (continuumPhase_deriv p x).const_mul a

/-- The continuum differential operator has exactly the symbol obtained
from the fixed-mode limits of the finite reflected kernels. -/
theorem continuumDirac_on_wave (β p x : ℝ) (z : ℂ × ℂ) :
    continuumDirac β (continuumSpinorWave p z) x =
      continuumSpinorWave p (diracSymbol β p z) x := by
  unfold continuumDirac continuumSpinorWave
  rw [(continuumSpinorWave_deriv p x z.1).deriv, (continuumSpinorWave_deriv p x z.2).deriv]
  apply Prod.ext
  · simp only [diracSymbol, reflectionSymbol, Complex.ofReal_neg]
    linear_combination z.2 * reflectionPhase (p * x) * (p : ℂ) * Complex.I_sq
  · simp only [diracSymbol, reflectionSymbol, Complex.ofReal_neg]
    linear_combination z.1 * reflectionPhase (p * x) * (p : ℂ) * Complex.I_sq

def continuumSpinorPacket (offset : ℕ) (K : Finset ℤ) (f : ℤ → ℂ × ℂ) (x : ℝ) :
    ℂ × ℂ :=
  ∑ k ∈ K, continuumSpinorWave (reflectionMomentum offset k) (f k) x

theorem continuumDirac_on_packet (offset : ℕ) (β x : ℝ)
    (K : Finset ℤ) (f : ℤ → ℂ × ℂ) :
    continuumDirac β (continuumSpinorPacket offset K f) x =
      continuumSpinorPacket offset K (fun k => diracSymbol β (reflectionMomentum offset k) (f k)) x := by
  have hd1 := (HasDerivAt.fun_sum (u := K)
    (fun k _ => continuumSpinorWave_deriv (reflectionMomentum offset k) x (f k).1)).deriv
  have hd2 := (HasDerivAt.fun_sum (u := K)
    (fun k _ => continuumSpinorWave_deriv (reflectionMomentum offset k) x (f k).2)).deriv
  unfold continuumDirac continuumSpinorPacket
  simp only [Prod.fst_sum, Prod.snd_sum, continuumSpinorWave]
  rw [hd1, hd2]
  apply Prod.ext
  · simp only [Prod.fst_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [diracSymbol, reflectionSymbol, Complex.ofReal_neg]
    linear_combination (f k).2 * reflectionPhase (reflectionMomentum offset k * x) *
      (reflectionMomentum offset k : ℂ) * Complex.I_sq
  · simp only [Prod.snd_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [diracSymbol, reflectionSymbol, Complex.ofReal_neg]
    linear_combination (f k).1 * reflectionPhase (reflectionMomentum offset k * x) *
      (reflectionMomentum offset k : ℂ) * Complex.I_sq

private theorem reflectionPhase_integerMomentum (k : ℤ) :
    reflectionPhase (reflectionMomentum 0 k) = 1 := by
  unfold reflectionPhase reflectionMomentum
  have h : (((2 * Real.pi * ((k : ℝ) - (0 : ℕ) / 2) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem reflectionPhase_halfIntegerMomentum (k : ℤ) :
    reflectionPhase (reflectionMomentum 1 k) = -1 := by
  have h : reflectionMomentum 1 k = reflectionMomentum 0 k + -Real.pi := by
    unfold reflectionMomentum
    push_cast
    ring
  have hπ : reflectionPhase (-Real.pi) = -1 := by
    unfold reflectionPhase
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h, reflectionPhase_add, reflectionPhase_integerMomentum, hπ, one_mul]

theorem continuumSpinorWave_periodic (k : ℤ) (z : ℂ × ℂ) (x : ℝ) :
    continuumSpinorWave (reflectionMomentum 0 k) z (x + 1) =
      continuumSpinorWave (reflectionMomentum 0 k) z x := by
  simp only [continuumSpinorWave, mul_add, mul_one, reflectionPhase_add,
    reflectionPhase_integerMomentum]

theorem continuumSpinorWave_antiperiodic (k : ℤ) (z : ℂ × ℂ) (x : ℝ) :
    continuumSpinorWave (reflectionMomentum 1 k) z (x + 1) =
      -continuumSpinorWave (reflectionMomentum 1 k) z x := by
  simp only [continuumSpinorWave, mul_add, mul_one, reflectionPhase_add,
    reflectionPhase_halfIntegerMomentum, mul_neg, mul_one]
  rfl

end

end MarkovScattering.Spacetime
