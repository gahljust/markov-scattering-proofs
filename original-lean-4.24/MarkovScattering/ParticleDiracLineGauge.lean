import MarkovScattering.ParticleDiracLinePermutations

/-! The marked gauge shift leaves the actual electron-line phase
observation unchanged, with external states prepared by the Dirac numerator. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix
noncomputable section
variable {n : ℕ}

theorem photonLine_add_scaled (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε a : Momentum) (c : ℂ) (u v : Spinor) :
    photonLine m p k q e (ε+c • a) u v =
      photonLine m p k q e ε u v + c * photonLine m p k q e a u v := by
  simp only [photonLine,orderedPhotonTerm,slash_add,slash_smul,Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

/-- Gauge invariance at arbitrary multiplicity, in the fixed open electron
line, for one marked photon at a time (the mark ranges over all photons). -/
theorem photonObserve_gauge_shift (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (c : ℂ) (u v : Spinor)
    (hu : freeKinetic p m *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ i, q i) + k) m = 0)
    (hin : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), virtuality (prefixMomentum p (q ∘ σ) i.succ) m ≠ 0)
    (hout : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      virtuality (prefixMomentum p (q ∘ σ) i.castSucc + k) m ≠ 0) :
    photonObserve m p k q e (ε+c • k) u v = photonObserve m p k q e ε u v := by
  rw [photonObserve_eq_line,photonObserve_eq_line,photonLine_add_scaled,
    photonLine_ward m p k q e u v hu hv hin hout,mul_zero,add_zero]

/-- The numerator supplies both endpoint equations when the external
four-momenta have the same squared mass. -/
theorem photonObserve_gauge_shift_on_shell (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (c : ℂ) (u₀ v₀ : Spinor)
    (hu : virtuality p m = 0) (hv : virtuality (p+(∑ i, q i)+k) m = 0)
    (hin : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), virtuality (prefixMomentum p (q ∘ σ) i.succ) m ≠ 0)
    (hout : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      virtuality (prefixMomentum p (q ∘ σ) i.castSucc + k) m ≠ 0) :
    let u := freeNumerator p m *ᵥ u₀
    let v := v₀ ᵥ* freeNumerator (p+(∑ i, q i)+k) m
    photonObserve m p k q e (ε+c • k) u v = photonObserve m p k q e ε u v := by
  exact photonObserve_gauge_shift m p k q e ε c _ _
    (numerator_on_shell _ _ hu u₀ v₀).1
    (numerator_on_shell _ _ hv u₀ v₀).2 hin hout

end
end MarkovScattering.ParticleDiracLine
