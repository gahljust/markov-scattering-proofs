import MarkovScattering.ParticleDiracLineGauge

/-! The two-photon case of the all-orders experiment reduces to the two
usual electron propagators. Momenta are signed into the electron line. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix
noncomputable section

theorem photonObserve_two (m : ℂ) (p k q e ε : Momentum) (u v : Spinor) :
    photonObserve (n := 1) m p k (fun _ => q) (fun _ => e) ε u v =
      v ⬝ᵥ (slash e *ᵥ (freePropagator (p+k) m *ᵥ (slash ε *ᵥ u))) +
      v ⬝ᵥ (slash ε *ᵥ (freePropagator (p+q) m *ᵥ (slash e *ᵥ u))) := by
  rw [photonObserve_eq_line,photonLine]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {(1 : Equiv.Perm (Fin 1))} := by
    ext σ
    have hσ : σ = 1 := Equiv.ext (fun _ => Subsingleton.elim _ _)
    simp [hσ]
  rw [huniv,Finset.sum_singleton,Fin.sum_univ_two]
  simp only [Function.comp_def,orderedPhotonTerm]
  have hc (H : Fin 2 → SpinMatrix) (V : Fin 1 → SpinMatrix) :
      outgoing H V v 0 = (v ᵥ* V 0) ᵥ* H 0 := by
    simpa using outgoing_castSucc H V v (0:Fin 1)
  have hs (G : Fin 2 → SpinMatrix) (V : Fin 1 → SpinMatrix) :
      incoming G V u 1 = G 1 *ᵥ (V 0 *ᵥ u) := by
    simpa using incoming_succ G V u (0:Fin 1)
  rw [hc,incoming_zero]
  rw [show (1 : Fin 2) = Fin.last 1 from rfl,outgoing_last]
  rw [← show (1 : Fin 2) = Fin.last 1 from rfl,hs]
  simp only [prefixMomentum_zero]
  rw [show (1 : Fin 2) = Fin.last 1 from rfl,prefixMomentum_last]
  simp only [Fintype.sum_unique]
  rw [← Matrix.dotProduct_mulVec,← Matrix.dotProduct_mulVec]

end
end MarkovScattering.ParticleDiracLine
