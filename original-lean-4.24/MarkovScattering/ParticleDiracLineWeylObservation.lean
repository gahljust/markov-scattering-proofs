import MarkovScattering.ParticleDiracLineWeyl

/-! The local Weyl-orbital gates can be used in the very same stochastic
word construction. The similarity is applied gate by gate, and changes
only the coordinates of the preparation and output row. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix
noncomputable section

def asWeylGate (M : SpinMatrix) : SpinMatrix := toWeyl * M * fromWeyl

private theorem asWeylGate_action (M : SpinMatrix) (u : Spinor) :
    asWeylGate M *ᵥ (toWeyl *ᵥ u) = toWeyl *ᵥ (M *ᵥ u) := by
  rw [asWeylGate,Matrix.mulVec_mulVec,mul_assoc _ fromWeyl toWeyl,fromWeyl_toWeyl,mul_one,
    ← Matrix.mulVec_mulVec]

theorem push_asWeylGate (w : List SpinMatrix) (u : Spinor) :
    push (toWeyl *ᵥ u) (w.map asWeylGate) = toWeyl *ᵥ push u w := by
  induction w generalizing u with
  | nil => rfl
  | cons A w ih =>
    change push (asWeylGate A *ᵥ (toWeyl *ᵥ u)) (w.map asWeylGate) =
      toWeyl *ᵥ push (A *ᵥ u) w
    rw [asWeylGate_action,ih]

private theorem pull_push_pairing (u v : Spinor) (w : List SpinMatrix) :
    u ⬝ᵥ pull v w = v ⬝ᵥ push u w := by
  rw [dotProduct_comm]
  induction w generalizing u with
  | nil => rfl
  | cons M w ih =>
    change ((Mᵀ *ᵥ pull v w) ⬝ᵥ u) = v ⬝ᵥ push (M *ᵥ u) w
    rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,ih]

theorem blockObserve_asWeylGate {C : Type*} [Fintype C] [DecidableEq C]
    (u v : Spinor) (w : List (C → SpinMatrix)) :
    blockObserve (toWeyl *ᵥ u) (v ᵥ* fromWeyl)
      (w.map (fun g c => asWeylGate (g c))) = blockObserve u v w := by
  rw [blockObserve_eq,blockObserve_eq]
  apply Finset.sum_congr rfl
  intro c _
  rw [pull_push_pairing,pull_push_pairing]
  simp only [List.map_map]
  change (v ᵥ* fromWeyl) ⬝ᵥ push (toWeyl *ᵥ u) (w.map (fun g => asWeylGate (g c))) =
    v ⬝ᵥ push u (w.map (fun g => g c))
  rw [show w.map (fun g => asWeylGate (g c)) = (w.map (fun g => g c)).map asWeylGate from
    by simp [List.map_map,Function.comp_def],push_asWeylGate,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,fromWeyl_toWeyl,
    Matrix.vecMul_one]

variable {n : ℕ}

/-- The actual stochastic observation with Weyl orbital gates and the
matching incoming and outgoing Weyl coordinates. -/
def weylPhotonObserve (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) : ℂ :=
  blockObserve (toWeyl *ᵥ u) (v ᵥ* fromWeyl)
    ((photonSchedule m p k q e ε).map (fun g c => asWeylGate (g c)))

theorem weylPhotonObserve_eq (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) :
    weylPhotonObserve m p k q e ε u v = photonObserve m p k q e ε u v :=
  blockObserve_asWeylGate _ _ _

theorem weylPhotonObserve_ward (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (u v : Spinor) (hu : freeKinetic p m *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ i, q i) + k) m = 0)
    (hin : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), virtuality (prefixMomentum p (q ∘ σ) i.succ) m ≠ 0)
    (hout : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      virtuality (prefixMomentum p (q ∘ σ) i.castSucc + k) m ≠ 0) :
    weylPhotonObserve m p k q e k u v = 0 := by
  rw [weylPhotonObserve_eq]
  exact photonObserve_ward m p k q e u v hu hv hin hout

end
end MarkovScattering.ParticleDiracLine
