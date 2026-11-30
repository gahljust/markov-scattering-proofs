import MarkovScattering.SpeciesTreeWardMarkov

/-! The kinetic entries used by the positive line experiment are local:
each transition inserts at most two photons. -/

namespace MarkovScattering.SpeciesTree.Ward

open Matrix
noncomputable section

variable {I J : Type*} [Fintype J] [DecidableEq J]

theorem coupled_zero_of_largeRaise (p : I → ℂ) (q e : J → I → ℂ) (μ : I)
    (S T : PhotonState J) (h : S.card + 1 < T.card) : coupled p q e μ S T = 0 := by
  have hne : S ≠ T := by
    intro he
    subst T
    omega
  have hj (j : J) : insert j S ≠ T := by
    intro he
    have hh := Finset.card_insert_le j S
    rw [he] at hh
    omega
  simp [coupled,kineticDiagonal,potential,insertPhoton,Matrix.sum_apply,Matrix.diagonal_apply_ne _ hne,hj]

variable [Fintype I]

/-- At most two unmarked photons participate in any one scalar transition.
All higher multiplicities arise through consecutive local transfers. -/
theorem kinetic_zero_of_largeRaise (g : I → I → ℂ) (m : ℂ) (p : I → ℂ) (q e : J → I → ℂ)
    (S T : PhotonState J) (h : S.card + 2 < T.card) :
    kinetic g m (coupled p q e) S T = 0 := by
  have hne : S ≠ T := by
    intro he
    subst T
    omega
  simp only [kinetic,contract,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.one_apply_ne hne,smul_zero,sub_zero,Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun μ _ => Finset.sum_eq_zero (fun ν _ => ?_))
  suffices hh : (∑ U, coupled p q e μ S U * coupled p q e ν U T) = 0 by rw [hh,smul_zero]
  apply Finset.sum_eq_zero
  intro U _
  by_cases hSU : S.card + 1 < U.card
  · rw [coupled_zero_of_largeRaise p q e μ S U hSU,zero_mul]
  · rw [coupled_zero_of_largeRaise p q e ν U T (by omega),mul_zero]

/-- The marked insertion adds at most one unmarked photon with it,
so its only nontrivial contact is the scalar seagull. -/
theorem marked_zero_of_largeRaise (g : I → I → ℂ) (p k : I → ℂ) (q e : J → I → ℂ)
    (ε : I → ℂ) (S T : PhotonState J) (h : S.card + 1 < T.card) :
    marked g (coupled p q e) (coupled (p+k) q e) ε S T = 0 := by
  simp only [marked,contract,scalarComponents,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,
    Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    coupled_zero_of_largeRaise _ _ _ _ _ _ h,smul_zero,Finset.sum_const_zero,add_zero]

end
end MarkovScattering.SpeciesTree.Ward
