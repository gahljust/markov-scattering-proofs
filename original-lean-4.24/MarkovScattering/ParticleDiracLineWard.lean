import MarkovScattering.ParticleDiracLine
import Mathlib.Data.Fintype.Perm

/-! Fixed-order telescoping of a longitudinal marked photon, followed by
the complete Bose sum over the unmarked photon orders. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix

noncomputable section
variable {n : ℕ}

/-- Products nearest to the incoming column act first. -/
def incoming (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor) :
    Fin (n+1) → Spinor :=
  Fin.induction u (fun i x => G i.succ *ᵥ (V i *ᵥ x))

/-- The outgoing covector is extended backwards to the specified cut. -/
def outgoing (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (v : Spinor) :
    Fin (n+1) → Spinor :=
  Fin.reverseInduction v (fun i x => (x ᵥ* V i) ᵥ* G i.castSucc)

@[simp] theorem incoming_zero (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor) :
    incoming G V u 0 = u := by simp [incoming]

@[simp] theorem outgoing_last (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (v : Spinor) :
    outgoing G V v (Fin.last n) = v := by simp [outgoing]

theorem incoming_succ (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor) (i : Fin n) :
    incoming G V u i.succ = G i.succ *ᵥ (V i *ᵥ incoming G V u i.castSucc) := by
  simp only [incoming,Fin.induction_succ]

theorem outgoing_castSucc (G : Fin (n+1) → SpinMatrix) (V : Fin n → SpinMatrix) (v : Spinor) (i : Fin n) :
    outgoing G V v i.castSucc = (outgoing G V v i.succ ᵥ* V i) ᵥ* G i.castSucc := by
  simp only [outgoing,Fin.reverseInduction_castSucc]

/-- On one fixed unmarked order, all marked insertion positions cancel.
Only the two external on-shell equations and the two local inverse
identities are needed. The matrices at different momenta need not commute. -/
theorem ordered_telescoping (A B G H : Fin (n+1) → SpinMatrix)
    (V : Fin n → SpinMatrix) (u v : Spinor)
    (hu : A 0 *ᵥ u = 0) (hv : v ᵥ* B (Fin.last n) = 0)
    (hin : ∀ i : Fin n, A i.succ * G i.succ = 1)
    (hout : ∀ i : Fin n, H i.castSucc * B i.castSucc = 1) :
    ∑ j, outgoing H V v j ⬝ᵥ ((B j-A j) *ᵥ incoming G V u j) = 0 := by
  simp only [Matrix.sub_mulVec,dotProduct_sub,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j => outgoing H V v j ⬝ᵥ (B j *ᵥ incoming G V u j)),
    Fin.sum_univ_succ (fun j => outgoing H V v j ⬝ᵥ (A j *ᵥ incoming G V u j))]
  have hfirst : outgoing H V v (Fin.last n) ⬝ᵥ
      (B (Fin.last n) *ᵥ incoming G V u (Fin.last n)) = 0 := by
    rw [Matrix.dotProduct_mulVec,outgoing_last,hv,zero_dotProduct]
  have hlast : outgoing H V v 0 ⬝ᵥ (A 0 *ᵥ incoming G V u 0) = 0 := by
    rw [incoming_zero,hu,dotProduct_zero]
  rw [hfirst,hlast,add_zero,zero_add,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.dotProduct_mulVec,outgoing_castSucc,Matrix.vecMul_vecMul,hout,Matrix.vecMul_one,
    ← Matrix.dotProduct_mulVec,incoming_succ,Matrix.mulVec_mulVec,hin,Matrix.one_mulVec]

/-- Channel momentum after the first j in a fixed ordered sequence. -/
def prefixMomentum (p : Momentum) (q : Fin n → Momentum) (j : Fin (n+1)) : Momentum :=
  p + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), q i

@[simp] theorem prefixMomentum_zero (p : Momentum) (q : Fin n → Momentum) :
    prefixMomentum p q 0 = p := by simp [prefixMomentum]

@[simp] theorem prefixMomentum_last (p : Momentum) (q : Fin n → Momentum) :
    prefixMomentum p q (Fin.last n) = p + ∑ i, q i := by
  rw [prefixMomentum,Finset.filter_true_of_mem (fun i _ => i.isLt)]

def orderedPhotonTerm (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) (j : Fin (n+1)) : ℂ :=
  outgoing (fun i => freePropagator (prefixMomentum p q i+k) m) (fun i => slash (e i)) v j ⬝ᵥ
    (slash ε *ᵥ incoming (fun i => freePropagator (prefixMomentum p q i) m) (fun i => slash (e i)) u j)

theorem orderedPhoton_ward (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (u v : Spinor) (hu : freeKinetic p m *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ i, q i) + k) m = 0)
    (hin : ∀ i : Fin n, virtuality (prefixMomentum p q i.succ) m ≠ 0)
    (hout : ∀ i : Fin n, virtuality (prefixMomentum p q i.castSucc + k) m ≠ 0) :
    ∑ j, orderedPhotonTerm m p k q e k u v j = 0 := by
  let A := fun i => freeKinetic (prefixMomentum p q i) m
  let B := fun i => freeKinetic (prefixMomentum p q i+k) m
  let G := fun i => freePropagator (prefixMomentum p q i) m
  let H := fun i => freePropagator (prefixMomentum p q i+k) m
  let V := fun i => slash (e i)
  have h : (∑ j, orderedPhotonTerm m p k q e k u v j) =
      ∑ j, outgoing H V v j ⬝ᵥ ((B j-A j) *ᵥ incoming G V u j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp [orderedPhotonTerm,A,B,G,H,V,kinetic_shift]
  rw [h]
  exact ordered_telescoping A B G H V u v
    (by simpa [A] using hu) (by simpa [B] using hv)
    (fun i => (freePropagator_inverse _ _ (hin i)).1) (fun i => (freePropagator_inverse _ _ (hout i)).2)

/-- The full labelled Bose sum, with every permutation of the unmarked
photons and every position of the marked photon. -/
def photonLine (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ j, orderedPhotonTerm m p k (q ∘ σ) (e ∘ σ) ε u v j

theorem photonLine_ward (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (u v : Spinor) (hu : freeKinetic p m *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ i, q i) + k) m = 0)
    (hin : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), virtuality (prefixMomentum p (q ∘ σ) i.succ) m ≠ 0)
    (hout : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      virtuality (prefixMomentum p (q ∘ σ) i.castSucc + k) m ≠ 0) :
    photonLine m p k q e k u v = 0 := by
  unfold photonLine
  apply Finset.sum_eq_zero
  intro σ _
  apply orderedPhoton_ward m p k (q ∘ σ) (e ∘ σ) u v hu _ (hin σ) (hout σ)
  simpa only [Function.comp_apply,Equiv.sum_comp σ q] using hv

end
end MarkovScattering.ParticleDiracLine
