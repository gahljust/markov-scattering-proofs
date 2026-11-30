import MarkovScattering.ParticleDiracLineMarkov
import Mathlib.GroupTheory.Perm.Fin

/-! Every choice of an unmarked order and marked position is literally a
unique permutation of the full photon label set. Label 0 is marked. -/

namespace MarkovScattering.ParticleDiracLine

noncomputable section
variable {n : ℕ}

def insertPhotonPermutation (σ : Equiv.Perm (Fin n)) (j : Fin (n+1)) : Equiv.Perm (Fin (n+1)) where
  toFun := j.insertNth 0 (fun i => (σ i).succ)
  invFun := Fin.cases j (fun i => j.succAbove (σ.symm i))
  left_inv i := by
    by_cases h : i=j
    · subst i
      simp
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq_iff.2 h
      simp
  right_inv i := by
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    · simp

@[simp] theorem insertPhotonPermutation_position (σ : Equiv.Perm (Fin n)) (j : Fin (n+1)) :
    insertPhotonPermutation σ j j = 0 := by simp [insertPhotonPermutation]

@[simp] theorem insertPhotonPermutation_other (σ : Equiv.Perm (Fin n)) (j : Fin (n+1)) (i : Fin n) :
    insertPhotonPermutation σ j (j.succAbove i) = (σ i).succ := by
  simp [insertPhotonPermutation]

private theorem insertPhotonPermutation_injective :
    Function.Injective (fun c : OrderChoice n => insertPhotonPermutation c.1 c.2) := by
  rintro ⟨σ,j⟩ ⟨τ,l⟩ hh
  change insertPhotonPermutation σ j = insertPhotonPermutation τ l at hh
  have hj : j=l := (insertPhotonPermutation τ l).injective (by
    rw [← hh,insertPhotonPermutation_position]
    simp only [hh,insertPhotonPermutation_position])
  subst l
  have hσ : σ=τ := by
    apply Equiv.ext
    intro i
    have hi := congrArg (fun π : Equiv.Perm (Fin (n+1)) => π (j.succAbove i)) hh
    simpa using hi
  subst τ
  rfl

/-- The marked-position parametrization uses all permutations exactly once. -/
def photonOrderEquiv (n : ℕ) : OrderChoice n ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨insertPhotonPermutation_injective,Fintype.card_congr
      ((Equiv.prodComm _ _).trans Equiv.Perm.decomposeFin.symm)⟩)

theorem photonLine_eq_permutations (m : ℂ) (p k : Momentum) (q e : Fin n → Momentum)
    (ε : Momentum) (u v : Spinor) :
    photonLine m p k q e ε u v = ∑ π : Equiv.Perm (Fin (n+1)),
      let c := (photonOrderEquiv n).symm π
      orderedPhotonTerm m p k (q ∘ c.1) (e ∘ c.1) ε u v c.2 := by
  simpa only [photonLine,Fintype.sum_prod_type] using
    (Equiv.sum_comp (photonOrderEquiv n).symm
      (fun c => orderedPhotonTerm m p k (q ∘ c.1) (e ∘ c.1) ε u v c.2)).symm

end
end MarkovScattering.ParticleDiracLine
