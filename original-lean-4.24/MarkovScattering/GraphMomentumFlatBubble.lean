import MarkovScattering.GraphMomentumFlatLimit
import MarkovScattering.ParallelLoops

/-! The two-line check of the general flat integral against the independently
computed scalar convolution and endpoint observation. -/

namespace MarkovScattering.GraphMomentum.FlatLoops
noncomputable section
open MeasureTheory RoutingTree Filter Topology

/-- One tree line, oriented from vertex one to vertex zero. -/
def bubbleTree : RoutingTree 1 := .attach .root 0

/-- The other line is a chord with the same orientation. -/
def bubbleSource : Unit → Fin 2 := fun _ => 1

def bubbleTarget : Unit → Fin 2 := fun _ => 0

def bubbleInjection (p : ℝ) : {z : Fin 2 → ℝ // ∑ i, z i = 0} :=
  ⟨ParallelLoops.injection p, ParallelLoops.conserved p⟩

/-- The two internal momenta are k and p-k for injection (p,-p). -/
theorem bubble_routed (p : ℝ) (r : Unit → ℝ) :
    routed bubbleTree bubbleSource bubbleTarget (bubbleInjection p).1 0 r = p - r () := by
  simp [routed, bubbleTree, bubbleSource, bubbleTarget, bubbleInjection, route, ParallelLoops.injection,
    chordBalance]
  change incidence 1 0 (r ()) (0 : Fin 2) = r ()
  simp [incidence]

/-- Explicit single-coordinate chart for the flat integral of the bubble. -/
theorem physicalIntegral_bubble (a b p : ℝ) :
    physicalIntegral bubbleTree bubbleSource bubbleTarget (fun _ => b) (fun _ => a)
      (bubbleInjection p) =
    (∫ k : ℝ, (a^2+k^2)⁻¹ * (b^2+(p-k)^2)⁻¹) / (2*Real.pi) := by
  have hchart := (volume_preserving_funUnique Unit ℝ).integral_comp'
    (fun k : ℝ => (a^2+k^2)⁻¹ * (b^2+(p-k)^2)⁻¹)
  change (∫ r : Unit → ℝ, (a^2+(r ())^2)⁻¹ * (b^2+(p-r ())^2)⁻¹) = _ at hchart
  simp only [physicalIntegral, Fintype.card_unique, pow_one, Fintype.prod_unique]
  change (1 / (2*Real.pi)) * (∫ r : Unit → ℝ,
    (b^2 + (routed bubbleTree bubbleSource bubbleTarget (bubbleInjection p).1 0 r)^2)⁻¹ *
    (a^2+(r ())^2)⁻¹) = _
  simp_rw [bubble_routed]
  simp_rw [mul_comm ((b^2 + _)⁻¹)]
  rw [hchart]
  ring

theorem physicalIntegral_bubble_eq_convolution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    physicalIntegral bubbleTree bubbleSource bubbleTarget (fun _ => b) (fun _ => a)
      (bubbleInjection p) = ScalarConvolution.convolution a b p / (4*a*b) := by
  rw [physicalIntegral_bubble]
  have h (k : ℝ) : ScalarBubble.line a k * ScalarBubble.line b (p-k) =
      (4*a*b) * ((a^2+k^2)⁻¹ * (b^2+(p-k)^2)⁻¹) := by
    simp only [ScalarBubble.line, div_eq_mul_inv]
    ring
  simp_rw [ScalarConvolution.convolution, h, integral_const_mul]
  field_simp [ha.ne', hb.ne', Real.pi_ne_zero]

/-- The independent finite endpoint readout yields the same normalized value. -/
theorem physicalIntegral_bubble_eq_readout {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    (physicalIntegral bubbleTree bubbleSource bubbleTarget (fun _ => b) (fun _ => a)
      (bubbleInjection p) : ℂ) =
    (ParallelLoops.graph a [b]).phaseReadout (ParallelLoops.injection p) / (4*(a : ℂ)*(b : ℂ)) := by
  rw [physicalIntegral_bubble_eq_convolution ha hb,
    ParallelLoops.readout_eq_integral ha [b] (by simpa using hb)]
  simp [ParallelLoops.integral, ScalarConvolution.convolution]

/-- The normalized endpoint observation is also the limit of the momentum-grid
measurements, with the spacing and grid tolerances of the general theorem. -/
theorem calibrated_bubble_tends_to_readout {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ, ∀ᶠ k in atTop,
      dist (calibrated k hδ bubbleTree bubbleSource bubbleTarget (fun _ => hb) (fun _ => ha)
        (bubbleInjection p))
        ((ParallelLoops.graph a [b]).phaseReadout (ParallelLoops.injection p) /
          (4*(a : ℂ)*(b : ℂ))) < ε := by
  rw [← physicalIntegral_bubble_eq_readout ha hb p]
  exact finite_markov_to_flat bubbleTree bubbleSource bubbleTarget (fun _ => hb) (fun _ => ha)
    (bubbleInjection p) hε

end
end MarkovScattering.GraphMomentum.FlatLoops
