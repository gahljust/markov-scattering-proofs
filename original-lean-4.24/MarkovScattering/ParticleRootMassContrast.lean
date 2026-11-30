import MarkovScattering.ParticleRootMassMarked
import Mathlib.Tactic.LinearCombination

/-! One additional observable quarter turn creates three-family charged
mixing even with identical unsigned mass transitions and rest singular values.
The quartet is invariant under independent choices of the mass-state phases. -/

namespace MarkovScattering.ParticleRootMass

open scoped BigOperators Matrix ComplexConjugate

noncomputable section

def phaseTag : Fin 3 → ℂ := ![1,Complex.I,1]

def dressed (L : FamilyLaw) (u v : Fin 3) : ℂ := phaseTag u * L.matrix u v

theorem dressed_unmarked (L : FamilyLaw) (u v : Fin 3) :
    Complex.normSq (dressed L u v) = (L.matrix u v)^2 := by
  unfold dressed
  rw [map_mul]
  have ht : Complex.normSq (phaseTag u) = 1 := by
    fin_cases u <;> norm_num [phaseTag]
  simp [ht, Complex.normSq_ofReal, pow_two]

theorem left_gram_dressed (L : FamilyLaw) (u v : Fin 3) :
    (∑ k, star (dressed L k u) * dressed L k v) =
    ∑ k, (L.matrix k u : ℂ) * (L.matrix k v : ℂ) := by
  apply Finset.sum_congr rfl
  intro k _
  have hk : star (phaseTag k) * phaseTag k = 1 := by
    fin_cases k <;> norm_num [phaseTag]
  simp only [dressed, star_mul', Complex.star_def, Complex.conj_ofReal]
  change star (phaseTag k) * _ * (phaseTag k * _) = _
  linear_combination (L.matrix k u : ℂ) * L.matrix k v * hk

def overlap (i j : Fin 3) : ℂ := ∑ u, (wave i u : ℂ) * phaseTag u * (wave j u : ℂ)

def waveNorm : Fin 3 → ℝ := ![2,6,3]

def transitionOdds (i j : Fin 3) : ℝ :=
  Complex.normSq (overlap i j) / (waveNorm i * waveNorm j)

/-- J from unnormalized orthogonal columns. The denominator is the product
of the four squared column norms needed to normalize the quartet. -/
def quartet : ℝ :=
  (overlap 0 0 * overlap 1 1 * star (overlap 0 1) * star (overlap 1 0)).im /
    (waveNorm 0 * waveNorm 1)^2

theorem mixed_transition_table (i j : Fin 3) :
    transitionOdds i j = (!![1/2,1/6,1/3; 1/6,13/18,1/9; 1/3,1/9,5/9] :
      Matrix (Fin 3) (Fin 3) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionOdds, overlap, waveNorm, wave, phaseTag, Fin.sum_univ_succ,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem quartet_value : quartet = 1/18 := by
  norm_num [quartet, overlap, wave, waveNorm, phaseTag, Fin.sum_univ_succ,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem quartet_rephasing (a b c d x y z w : ℂ)
    (hx : star x*x = 1) (hy : star y*y = 1) (hz : star z*z = 1) (hw : star w*w = 1) :
    (star x*a*z) * (star y*b*w) * star (star x*c*w) * star (star y*d*z) =
      a*b*star c*star d := by
  simp only [star_mul', star_star]
  calc
    _ = (a*b*star c*star d) * (star x*x) * (star y*y) * (star z*z) * (star w*w) := by ring
    _ = _ := by rw [hx,hy,hz,hw]; simp only [mul_one]

end
end MarkovScattering.ParticleRootMass
