import MarkovScattering.SpacetimeReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Spatial Wilson vertices for the 3+1 massive nearest-link spinor readout.
The Clifford matrices are parameters in the algebraic result. The equal
on-site mass cancels from the Ward difference. -/

namespace MarkovScattering.ParticlePhoton
open Filter Topology
open scoped BigOperators
noncomputable section

abbrev Momentum := Fin 3 → ℝ

/-- Exact free spatial slope with the value at zero spacing filled in. -/
def freeSlope (a p : ℝ) : ℝ := p * Real.sinc (a*p)

/-- The coefficient of a link-center Fourier component in direction j. -/
def midpointFactor (a p k : ℝ) : ℝ := Real.cos (a*(p+k/2))

/-- The Wilson integral supplies the sinc factor missing from a bare
midpoint approximation to the continuum vector potential. -/
def wilsonFactor (a p k : ℝ) : ℝ :=
  Real.sinc (a*k/2) * midpointFactor a p k

theorem freeSlope_eq_div {a : ℝ} (ha : a ≠ 0) (p : ℝ) :
    freeSlope a p = Real.sin (a*p)/a := by
  by_cases hp : p = 0
  · simp [freeSlope, hp]
  · rw [freeSlope, Real.sinc_of_ne_zero (mul_ne_zero ha hp)]
    field_simp

/-- The line-integrated gradient is exact at every spacing. -/
theorem wilson_gradient (a p k : ℝ) :
    k * wilsonFactor a p k = freeSlope a (p+k) - freeSlope a p := by
  by_cases ha : a=0
  · simp [ha, freeSlope, wilsonFactor, midpointFactor]
  · rw [freeSlope_eq_div ha, freeSlope_eq_div ha]
    by_cases hk : k=0
    · simp [hk]
    unfold wilsonFactor midpointFactor
    rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero ha hk) (by norm_num))]
    have hp₁ : a*(p+k) = a*(p+k/2)+a*k/2 := by ring
    have hp₂ : a*p = a*(p+k/2)-a*k/2 := by ring
    rw [hp₁, hp₂, Real.sin_add, Real.sin_sub]
    field_simp
    ring

/-- The genuine Bloch symbol of the compensated Weyl/Dirac row, including
its momentum-independent four-orbital mass matrix. -/
def freeBlock (α : Fin 3 → ℂ) (mass a : ℝ) (β : ℂ) (p : Momentum) : ℂ :=
  (mass : ℂ)*β + ∑ j, α j * (freeSlope a (p j) : ℂ)

/-- First order spatial vertex in any matrix entry. It keeps the full
nonzero photon momentum, so finite-spacing longitudinal insertions are exact. -/
def wilsonVertex (α : Fin 3 → ℂ) (q a : ℝ) (p k : Momentum)
    (ε : Fin 3 → ℂ) : ℂ :=
  -(q : ℂ) * ∑ j, α j * ε j * (wilsonFactor a (p j) (k j) : ℂ)

theorem wilsonWard (α : Fin 3 → ℂ) (q mass a : ℝ) (β : ℂ) (p k : Momentum) :
    wilsonVertex α q a p k (fun j => (k j : ℂ)) =
      -(q : ℂ) * (freeBlock α mass a β (p+k) - freeBlock α mass a β p) := by
  unfold wilsonVertex freeBlock
  congr 1
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun x : ℝ => (x : ℂ)) (wilson_gradient a (p j) (k j))
  simp only [Complex.ofReal_mul, Complex.ofReal_sub] at h
  rw [mul_assoc, h, mul_sub]
  rfl

theorem wilsonVertex_tendsto (α : Fin 3 → ℂ) (q : ℝ) (p k : Momentum)
    (ε : Fin 3 → ℂ) :
    Tendsto (fun a : ℝ => wilsonVertex α q a p k ε) (𝓝 0)
      (𝓝 (-(q : ℂ) * ∑ j, α j * ε j)) := by
  have hc (j : Fin 3) : Continuous (fun a : ℝ => (wilsonFactor a (p j) (k j) : ℂ)) := by
    unfold wilsonFactor midpointFactor
    fun_prop
  have h : Continuous (fun a : ℝ => wilsonVertex α q a p k ε) := by
    unfold wilsonVertex
    exact continuous_const.mul (continuous_finset_sum _ (fun j _ => continuous_const.mul (hc j)))
  simpa [wilsonVertex, wilsonFactor, midpointFactor] using h.continuousAt.tendsto (x := 0)

/-- A photon along z has an exact nonzero x insertion whenever the incoming
matter wave has zero x component and the chosen Dirac entry sees α_x. -/
theorem transverse_x_vertex (α : Fin 3 → ℂ) (q a : ℝ) (p k : Momentum)
    (hp : p 0 = 0) (hk : k 0 = 0) :
    wilsonVertex α q a p k (Pi.single 0 1) = -(q : ℂ)*α 0 := by
  classical
  unfold wilsonVertex
  congr 1
  have he (j : Fin 3) :
      α j * (Pi.single (0 : Fin 3) 1 : Fin 3 → ℂ) j * (wilsonFactor a (p j) (k j) : ℂ) =
        if j=0 then α 0 else 0 := by
    by_cases hj : j=0
    · subst j
      simp [hp, hk, wilsonFactor, midpointFactor]
    · simp [hj]
  simp_rw [he]
  simp

/-- The r-th term of a Wilson link exponential carries a factor a^r.
After the nearest-neighbor derivative's 1/a calibration, every higher
contact gate vanishes at zero spacing when its remaining multiplier
has a finite limit. -/
theorem higher_contact_tendsto (r : ℕ) (hr : 2 ≤ r)
    (F : ℝ → ℂ) (L : ℂ) (hF : Tendsto F (𝓝 0) (𝓝 L)) :
    Tendsto (fun a : ℝ => (a : ℂ)^(r-1) * F a) (𝓝 0) (𝓝 0) := by
  have ha : Tendsto (fun a : ℝ => (a : ℂ)^(r-1)) (𝓝 0) (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto).pow (r-1)
    simpa [zero_pow (show r-1 ≠ 0 by omega)] using h
  simpa only [zero_mul] using ha.mul hF

end
end MarkovScattering.ParticlePhoton
