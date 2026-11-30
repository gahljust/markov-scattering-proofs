import MarkovScattering.ParticleExchangeSpatial
import MarkovScattering.ParticleChargeTreeNetwork

/-! On a network of actual sourced charged lines each exchanged photon
may have a different spatial direction, frequency and Markov clock. -/
namespace MarkovScattering.ParticleExchange
open ParticlePhoton (maxwellRho)
open ParticleSewnLine ParticleDiracLine ParticleChargeTreeWard ParticleChargeTreeNetwork
noncomputable section

def metricKernel (k : Momentum) (i j : Fin 4) : ℂ :=
  (if i=j then metricSign i else 0) / minkowskiSquare k

def observerKernel (T S : ℂ) (k : Momentum) (i j : Fin 4) : ℂ :=
  if i=0 ∧ j=0 then -S else if i=0 ∨ j=0 then 0 else
    T*((if i=j then 1 else 0)-S*k i*k j)

private def spatialShift (k : Momentum) (i : Fin 4) : ℂ :=
  (if i=0 then -k i else k i)/(2*spacePair k k*minkowskiSquare k)

theorem observerKernel_difference (k : Momentum) (hk : spacePair k k ≠ 0)
    (hr : minkowskiSquare k ≠ 0) (i j : Fin 4) :
    observerKernel (-(minkowskiSquare k)⁻¹) (spacePair k k)⁻¹ k i j =
    metricKernel k i j+k i*spatialShift k j+spatialShift k i*k j := by
  rw [square_space] at hr ⊢
  unfold observerKernel metricKernel spatialShift metricSign
  rw [square_space]
  split_ifs <;> simp_all <;> field_simp <;> ring

/-- The measured Coulomb and transverse kernels replace all covariant
propagators together in one physical charged-line network. Each edge
uses its own measured frequency in the global, unrotated spatial axes. -/
theorem network_exchange_from_observations
    {E J V : Type*} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] (host : Port E J → V) (L : V → ParticleSewnLine.Line)
    (k : E → Momentum) (q ε : J → Momentum) (hs : ∀ v, (L v).OnShell)
    (ht : Routed host L k q) (hr : NetworkRegular host L k q)
    (δ ν ω : E → ℝ) (hδ : ∀ e, 0 < δ e) (hν : ∀ e, 0 < ν e)
    (off : ∀ e, (ν e)^2-(ω e)^2 ≠ 0)
    (time : ∀ e, k e 0 = ω e) (space : ∀ e, spacePair (k e) (k e) = (ν e : ℂ)^2) :
    contract (fun e => observerKernel
      (transferReading (δ e) (maxwellRho (δ e) (ν e)) (2+(δ e)^2*(ω e)^2) : ℝ)
      (impulseScale (δ e) (maxwellRho (δ e) (ν e))*
        (2*(∑' n : ℕ, measuredMoment (δ e) (ν e) n)-1) : ℝ) (k e))
      (fun x => ∏ v, lineTensor host L k q ε v x) =
    contract (fun e => metricKernel (k e)) (fun x => ∏ v, lineTensor host L k q ε v x) := by
  let shift := fun e => spatialShift (k e)
  have hd (e : E) : minkowskiSquare (k e) = (ω e : ℂ)^2-(ν e : ℂ)^2 := by
    rw [square_space, time, space]
  have he (e : E) : ((ν e : ℂ)^2-(ω e : ℂ)^2) ≠ 0 := by exact_mod_cast off e
  have htensor (e : E) (i j : Fin 4) := observerKernel_difference (k e)
    (by rw [space]; exact pow_ne_zero _ (by exact_mod_cast (hν e).ne'))
    (by rw [hd]; exact sub_ne_zero.mpr (sub_ne_zero.mp (he e)).symm) i j
  convert network_gauge_independent host L k q ε hs ht hr (fun e => metricKernel (k e))
    shift shift using 2
  funext e i j
  rw [measured_transfer _ _ _ (hδ e) (hν e) (off e),static_measured _ _ (hδ e) (hν e)]
  have h := htensor e i j
  rw [hd e,space e,← neg_sub ((ν e : ℂ)^2) ((ω e : ℂ)^2),inv_neg,neg_neg] at h
  simpa [shift] using h

end
end MarkovScattering.ParticleExchange
