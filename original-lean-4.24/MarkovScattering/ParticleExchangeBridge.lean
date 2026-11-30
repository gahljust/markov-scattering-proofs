import MarkovScattering.ParticleExchangeFrame
import MarkovScattering.ParticleExchangeReadout
import MarkovScattering.ParticleSewnLine

/-! The frame-selected response read from a positive free photon chain
agrees with the propagator used between the project's charged line currents. -/

namespace MarkovScattering.ParticleExchange
open ParticlePhoton ParticleSewnLine Matrix
noncomputable section

def aligned (ω κ : ℂ) : ParticleDiracLine.Momentum := ![ω,0,0,κ]

/-- Coordinates of the contravariant current represented by the covector
which the line measures against an upper-index external polarization. -/
def fromCovector (A : Fin 4 → ℂ) : CurrentCoordinates := ![A 0, -A 1, -A 2]

def evaluateForm (B : CurrentForm) (u v : CurrentCoordinates) : ℂ :=
  u ⬝ᵥ (B *ᵥ v)

theorem conserved_component (ω κ : ℂ) (hκ : κ ≠ 0) (A : Fin 4 → ℂ)
    (hA : longitudinal (aligned ω κ) A = 0) : A 3 = -(ω/κ)*A 0 := by
  have h : A 0 * ω + A 3 * κ = 0 := by
    simpa [longitudinal, aligned, Fin.sum_univ_succ] using hA
  field_simp
  linear_combination h

/-- Once the exchanged currents are conserved, the covariant-gauge
sewing already in the project coincides with the frame-selected form. -/
theorem exchange_eq_completed (ξ ω κ : ℂ) (hκ : κ ≠ 0) (hreg : κ^2-ω^2 ≠ 0)
    (A B : Fin 4 → ℂ) (hA : longitudinal (aligned ω κ) A = 0)
    (hB : longitudinal (aligned ω κ) B = 0) :
    exchange ξ (aligned ω κ) A B =
    evaluateForm (completedForm (1-(ω/κ)^2) (κ^2-ω^2)⁻¹) (fromCovector A) (fromCovector B) := by
  have ha := conserved_component ω κ hκ A hA
  have hb := conserved_component ω κ hκ B hB
  have hreg' : ω^2-κ^2 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hreg).symm
  unfold exchange
  rw [hA]
  simp [aligned,ParticleDiracLine.minkowskiSquare,metricSign,
    Fin.sum_univ_succ,evaluateForm,Matrix.mulVec,dotProduct,completedForm,fromCovector,ha,hb]
  field_simp
  ring

/-- Two frame tests and just one measured transverse entry. On conserved
currents this fixes the complete physical bilinear sewing. -/
theorem exchange_from_chain (δ ν ω : ℝ) (hδ : 0 < δ) (hν : 0 < ν)
    (hr : ν^2-ω^2 ≠ 0) (form : CurrentForm)
    (hinv : frameInvariant (1-((ω : ℂ)/ν)^2) form)
    (hT : form 1 1 = (transferReading δ (maxwellRho δ ν) (2+δ^2*ω^2) : ℝ))
    (ξ : ℂ) (A B : Fin 4 → ℂ) (ha : longitudinal (aligned ω ν) A = 0)
    (hb : longitudinal (aligned ω ν) B = 0) :
    evaluateForm form (fromCovector A) (fromCovector B) = exchange ξ (aligned ω ν) A B ∧
    form 0 0 = -(↑(impulseScale δ (maxwellRho δ ν) *
      (2*(∑' n : ℕ, measuredMoment δ ν n)-1)) : ℂ) := by
  have hn : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hreg : (ν : ℂ)^2-(ω : ℂ)^2 ≠ 0 := by exact_mod_cast hr
  rw [measured_transfer δ ν ω hδ hν hr] at hT
  push_cast at hT
  have h := (invariant_iff _ (nonnull_ratio ω ν hn hreg) form).mp hinv
  rw [hT] at h
  rw [h,static_measured δ ν hδ hν]
  refine ⟨(exchange_eq_completed ξ ω ν hn hreg A B ha hb).symm, ?_⟩
  simpa [completedForm] using density_from_transverse (ω : ℂ) (ν : ℂ) hn hreg

/-- Apply the measurement theorem to an actual attachment in the finite
sum of observed Dirac-line currents, including any number of real photons. -/
theorem assigned_exchange_from_chain {J : Type*} [Fintype J] [DecidableEq J]
    (L R : Line) (q e : J → ParticleDiracLine.Momentum) (S : Finset J)
    (hL : L.OnShell) (hR : R.OnShell)
    (hm : L.initial+R.initial+(∑ j, q j) = L.final+R.final)
    (hleft : SubsetRegular L (transfer L q S) q S)
    (hright : SubsetRegular R (-transfer L q S) q Sᶜ)
    (δ ν ω : ℝ) (hδ : 0 < δ) (hν : 0 < ν) (hr : ν^2-ω^2 ≠ 0)
    (route : transfer L q S = aligned ω ν) (form : CurrentForm)
    (hinv : frameInvariant (1-((ω : ℂ)/ν)^2) form)
    (hT : form 1 1 = (transferReading δ (maxwellRho δ ν) (2+δ^2*ω^2) : ℝ))
    (ξ : ℂ) :
    let A := assignedCurrent L (transfer L q S) q e S
    let B := assignedCurrent R (-transfer L q S) q e Sᶜ
    evaluateForm form (fromCovector A) (fromCovector B) = exchange ξ (transfer L q S) A B := by
  dsimp only
  have ha := assignedCurrent_left_ward L q e S hL (hleft.regular _ _ _ _)
  have hb := assignedCurrent_right_conserved L R q e S hm hR hright
  rw [route] at ha hb ⊢
  exact (exchange_from_chain δ ν ω hδ hν hr form hinv hT ξ _ _ ha hb).1

end
end MarkovScattering.ParticleExchange
