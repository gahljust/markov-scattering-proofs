import MarkovScattering.ParticleSevenPortLineBridge
import MarkovScattering.ParticleDiracLineResponse

namespace MarkovScattering.ParticleSevenPortLineBridge

open Matrix ParticleDiracLine SevenPortMatter
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Charges use the reading of the same spectator key as the composite moves. -/
def fibreCharge (k : Key) : ℂ := ((setReading k).2 : ℂ)/6

/-- The full marked-port source has the same ordered response as the
ordinary Dirac source, including the spinor coordinates of every endpoint. -/
theorem observedOrders_dirac (k : Key) (m : ℂ) (p : Momentum)
    (mom pol : J → Momentum) (u : Spinor) (T : Finset J) :
    let A := diracToPort k
    let Gp := amputatedDiagonal (fun S => observedPropagator k (sourceMomentum p mom S) m)
    let Gd := amputatedDiagonal (fun S => freePropagator (sourceMomentum p mom S) m)
    let Vp j := fibreCharge k • observedSlash k (pol j)
    let Vd j := fibreCharge k • slash (pol j)
    responseOrders Gp Vp (A *ᵥ u) T = A *ᵥ responseOrders Gd Vd u T := by
  dsimp only
  let A := diracToPort k
  let Gp := amputatedDiagonal (fun S => observedPropagator k (sourceMomentum p mom S) m)
  let Gd := amputatedDiagonal (fun S => freePropagator (sourceMomentum p mom S) m)
  let Vp j := fibreCharge k • observedSlash k (pol j)
  let Vd j := fibreCharge k • slash (pol j)
  have hG (S : Finset J) : Gp S * A = A * Gd S := by
    by_cases h : S = ∅ ∨ S = Finset.univ
    · simp [Gp,Gd,amputatedDiagonal,h]
    · simp only [Gp,Gd,amputatedDiagonal,if_neg h]
      exact observedPropagator_dirac _ _ _
  have hV (j : J) : Vp j * A = A * Vd j := observedVertex_dirac _ _ _
  have move {P Q : SpinMatrix} (h : P * A = A * Q) (w : Spinor) :
      P *ᵥ (A *ᵥ w) = A *ᵥ (Q *ᵥ w) := by rw [mulVec_mulVec, h, mulVec_mulVec]
  have hw (l : List J) : responseWord Gp Vp (A *ᵥ u) l = A *ᵥ responseWord Gd Vd u l := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [responseWord, ih]
      rw [move (hV j), move (hG _)]
  change responseOrders Gp Vp (A *ᵥ u) T = A *ᵥ responseOrders Gd Vd u T
  simp only [responseOrders, hw, mulVec_sum]

/-- The two actual subset inverses have identical amputated coefficients in
their respective orbital bases. Regularity is only required at internal
subset cells. -/
theorem observedSourcedInverse_dirac (k : Key) (m : ℂ) (p : Momentum)
    (mom pol : J → Momentum) (u : Spinor)
    (hreg : ∀ S : Finset J, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p mom S) m ≠ 0) :
    let A := diracToPort k
    let Dp := amputatedDiagonal (fun S => observedSlash k (sourceMomentum p mom S) - m • 1)
    let Dd := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p mom S) m)
    let Wp := affineSource (fun j => fibreCharge k • observedSlash k (pol j))
    let Wd := affineSource (fun j => fibreCharge k • slash (pol j))
    (sourcedKinetic Dp Wp)⁻¹ *ᵥ sourceBoundary (A *ᵥ u) =
      fun b => (A *ᵥ (fun i => ((sourcedKinetic Dd Wd)⁻¹ *ᵥ sourceBoundary u) (i,b.2))) b.1 := by
  dsimp only
  let A := diracToPort k
  let Gp := amputatedDiagonal (fun S => observedPropagator k (sourceMomentum p mom S) m)
  let Gd := amputatedDiagonal (fun S => freePropagator (sourceMomentum p mom S) m)
  let Dp := amputatedDiagonal (fun S => observedSlash k (sourceMomentum p mom S) - m • 1)
  let Dd := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p mom S) m)
  let Vp j := fibreCharge k • observedSlash k (pol j)
  let Vd j := fibreCharge k • slash (pol j)
  have hp (S : Finset J) : Dp S * Gp S = 1 := by
    by_cases h : S = ∅ ∨ S = Finset.univ
    · simp [Dp,Gp,amputatedDiagonal,h]
    · simp only [Dp,Gp,amputatedDiagonal,if_neg h]
      exact observedKinetic_mul_propagator _ _ _ (hreg S (fun he => h (.inl he)) (fun he => h (.inr he)))
  have hd (S : Finset J) : Dd S * Gd S = 1 := by
    by_cases h : S = ∅ ∨ S = Finset.univ
    · simp [Dd,Gd,amputatedDiagonal,h]
    · simp only [Dd,Gd,amputatedDiagonal,if_neg h]
      exact (freePropagator_inverse _ _ (hreg S (fun he => h (.inl he)) (fun he => h (.inr he)))).1
  change (sourcedKinetic Dp (affineSource Vp))⁻¹ *ᵥ sourceBoundary (A *ᵥ u) =
    fun b => (A *ᵥ (fun i => ((sourcedKinetic Dd (affineSource Vd))⁻¹ *ᵥ sourceBoundary u) (i,b.2))) b.1
  rw [affineSourcedInverse_eq_orders Dp Gp Vp _ hp (by simp [Dp,amputatedDiagonal]),
    affineSourcedInverse_eq_orders Dd Gd Vd _ hd (by simp [Dd,amputatedDiagonal])]
  funext b
  exact congrFun (observedOrders_dirac k m p mom pol u b.2) b.1

end
end MarkovScattering.ParticleSevenPortLineBridge
