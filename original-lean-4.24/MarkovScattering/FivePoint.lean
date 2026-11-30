import MarkovScattering.GraphRecursion

open scoped BigOperators

namespace MarkovScattering

variable {K : Type*} [Field K]

/-- The three consecutive gaps at five planar points. -/
def threeGapPath : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := fun _ _ h => h.symm
  loopless := fun a h => by
    change a.val + 1 = a.val ∨ a.val + 1 = a.val at h
    omega

private theorem orderSum_singleton (D : Finset (Fin 3) → K) (a : Fin 3) :
    orderSum D {a} = (D {a})⁻¹ := by
  rw [orderSum_delete D {a} (Finset.singleton_nonempty a)]
  simp [one_div]

private theorem orderSum_pair (D : Finset (Fin 3) → K) {a b : Fin 3} (hab : a ≠ b) :
    orderSum D {a, b} = ((D {a})⁻¹ + (D {b})⁻¹) / D {a, b} := by
  rw [orderSum_delete D {a, b} ⟨a, by simp⟩]
  simp [Finset.sum_insert, Finset.erase_insert_of_ne hab, hab,
    orderSum_singleton, add_comm]

theorem separated_end_gaps :
    Separated threeGapPath ({0} : Finset (Fin 3)) {2} := by
  constructor
  · decide
  · simp only [Finset.mem_singleton]
    rintro a rfl b rfl
    change ¬ ((0 : ℕ) + 1 = 2 ∨ 2 + 1 = 0)
    decide

/-- The five-point planar scalar formula. Each term uses a proper subset of the
three gaps. The separated end gaps give a product of singleton order sums. -/
theorem five_point_planar_scalar (D : Finset (Fin 3) → K)
    (hadd : AdditiveOn threeGapPath D {0, 1, 2})
    (hnz : ∀ ⦃T⦄, T ⊂ ({0, 1, 2} : Finset (Fin 3)) → T.Nonempty → D T ≠ 0) :
    rootOrderSum D {0, 1, 2} =
      1 / (D {0} * D {0, 1}) + 1 / (D {1} * D {0, 1}) +
      1 / (D {1} * D {1, 2}) + 1 / (D {2} * D {1, 2}) +
      1 / (D {0} * D {2}) := by
  let gaps : Finset (Fin 3) := {0, 1, 2}
  have h0 : gaps.erase 0 = {1, 2} := by decide
  have h1 : gaps.erase 1 = {0, 2} := by decide
  have h2 : gaps.erase 2 = {0, 1} := by decide
  have hend : ({0} ∪ {2} : Finset (Fin 3)) ⊂ gaps := by decide
  have hsplit : orderSum D {0, 2} = (D {0})⁻¹ * (D {2})⁻¹ := by
    have hsplit := orderSum_union_of_separated threeGapPath D separated_end_gaps
      (hadd.mono hend.1) (fun _ hT => hnz (Finset.ssubset_of_subset_of_ssubset hT hend))
    have hunion : ({0} ∪ {2} : Finset (Fin 3)) = {0, 2} := by decide
    simpa only [hunion, orderSum_singleton] using hsplit
  change rootOrderSum D gaps = _
  rw [rootOrderSum_delete D gaps ⟨0, by decide⟩]
  have hsum (f : Fin 3 → K) : (∑ a ∈ gaps, f a) = f 0 + (f 1 + f 2) := by
    change (∑ a ∈ insert (0 : Fin 3) (insert 1 {2}), f a) = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsum, h0, h1, h2, hsplit, orderSum_pair D (show (1 : Fin 3) ≠ 2 by decide),
    orderSum_pair D (show (0 : Fin 3) ≠ 1 by decide)]
  have inv_mul (a b : K) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by rw [mul_inv_rev, mul_comm]
  simp only [div_eq_mul_inv, one_mul, inv_mul, add_mul, add_assoc, add_comm, add_left_comm]

end MarkovScattering
