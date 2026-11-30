import MarkovScattering.FourPhase
import MarkovScattering.SpacetimeReflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Gauge transport in the phase-marked matter kernel. The lift is an
ordinary stochastic kernel even though the measured operator is complex. -/

namespace MarkovScattering.ParticlePhoton
open Spacetime
open scoped BigOperators
noncomputable section

variable {X V : Type*}

def linkTransport (q l : ℝ) : ℂ := reflectionPhase (-q*l)
def spinorRephase (q v : ℝ) : ℂ := reflectionPhase (q*v)

def gaugeShift (L : V → V → ℝ) (θ : V → ℝ) (x y : V) : ℝ :=
  L x y + (θ y - θ x)

def gaugedMatter (P : X → X → ℂ) (site : X → V) (q : ℝ)
    (L : V → V → ℝ) (x y : X) : ℂ :=
  P x y * linkTransport q (L (site x) (site y))

/-- Gauge covariance is an exact local identity before taking any operator
sum, Markov limit, or continuum limit. -/
theorem link_covariance (q l θx θy : ℝ) :
    linkTransport q (l+(θy-θx)) * spinorRephase q θy =
      spinorRephase q θx * linkTransport q l := by
  unfold linkTransport spinorRephase
  rw [← reflectionPhase_add, ← reflectionPhase_add]
  congr 1
  ring

theorem gauge_neutral (P : X → X → ℂ) (site : X → V) (L : V → V → ℝ) :
    gaugedMatter P site 0 L = P := by
  funext x y
  simp [gaugedMatter, linkTransport, reflectionPhase]

/-- Local mass and orbital mixing gates are unchanged when they stay at
the same spatial site and the connection has zero diagonal. -/
theorem gaugedMatter_onsite (P : X → X → ℂ) (site : X → V) (q : ℝ)
    (L : V → V → ℝ) (hd : ∀ v, L v v = 0)
    (x y : X) (h : site x = site y) : gaugedMatter P site q L x y = P x y := by
  simp [gaugedMatter, h, hd, linkTransport, reflectionPhase]

/-- Curvature is neutral under site rephasing. The formula applies to
oriented paths with multiple links; a triangle notation suffices here. -/
theorem loop_sum_gauge_invariant (L : V → V → ℝ) (θ : V → ℝ) (x y z : V) :
    gaugeShift L θ x y + gaugeShift L θ y z + gaugeShift L θ z x =
      L x y + L y z + L z x := by
  unfold gaugeShift
  ring

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem gaugedMatter_act_covariant (P : X → X → ℂ) (site : X → V) (q : ℝ)
    (L : V → V → ℝ) (θ : V → ℝ) (f : X → ℂ) (x : X) :
    FourPhase.act (gaugedMatter P site q (gaugeShift L θ))
      (fun y => spinorRephase q (θ (site y)) * f y) x =
      spinorRephase q (θ (site x)) * FourPhase.act (gaugedMatter P site q L) f x := by
  unfold FourPhase.act
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  unfold gaugedMatter gaugeShift
  calc
    _ = P x y * (linkTransport q (L (site x) (site y)+(θ (site y)-θ (site x))) *
        spinorRephase q (θ (site y))) * f y := by ring
    _ = _ := by rw [link_covariance]; ring

/-- The gauged observable is read from a normalized positive stochastic
step and its exact known calibration. -/
theorem gaugedMatter_positive_readout (P : X → X → ℂ) (site : X → V) (q : ℝ)
    (L : V → V → ℝ) (f : X → ℂ) (x : X) :
    let K := gaugedMatter P site q L
    (∀ a b, 0 ≤ FourPhase.kernel K a b) ∧
    (∀ a, ∑ b, FourPhase.kernel K a b = 1) ∧
    ((FourPhase.scale K : ℂ) *
      FourPhase.observe K (FourPhase.lift f) (x,0) = FourPhase.act K f x) := by
  dsimp only
  refine ⟨FourPhase.kernel_nonneg _,FourPhase.kernel_row _,?_⟩
  rw [FourPhase.observe_lift]
  simp only [FourPhase.phase, Matrix.cons_val_zero, one_mul]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (FourPhase.scale_pos _).ne')

omit [Fintype X] [DecidableEq X] in
/-- The infinitesimal vertex is the derivative of the same local hopping
coefficient. The charge is a supplied real calibration of the link phase. -/
theorem gaugedMatter_entry_derivative (P : X → X → ℂ) (site : X → V) (q : ℝ)
    (L : V → V → ℝ) (x y : X) :
    HasDerivAt (fun t : ℝ => gaugedMatter P site q (fun u v => t*L u v) x y)
      (P x y * ((-(q : ℂ)) * (L (site x) (site y) : ℂ) * Complex.I)) 0 := by
  let c := (-(q : ℂ))*(L (site x) (site y) : ℂ)*Complex.I
  have h := ((((hasDerivAt_id (0 : ℂ)).const_mul c).cexp).comp_ofReal).const_mul (P x y)
  have he (t : ℝ) :
      c * id (t : ℂ) = ((-q*(t*L (site x) (site y)) : ℝ) : ℂ) * Complex.I := by
    simp only [c, id_eq, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have h' : HasDerivAt (fun t : ℝ => P x y * Complex.exp (c * (t : ℂ))) (P x y * c) 0 := by
    simpa [id_eq] using h
  have heq : (fun t : ℝ => gaugedMatter P site q (fun u v => t*L u v) x y) =
      (fun t : ℝ => P x y * Complex.exp (c * (t : ℂ))) := by
    funext t
    unfold gaugedMatter linkTransport reflectionPhase
    rw [← (show c * (t : ℂ) = _ from he t)]
  rw [heq]
  exact h'

end
end MarkovScattering.ParticlePhoton
