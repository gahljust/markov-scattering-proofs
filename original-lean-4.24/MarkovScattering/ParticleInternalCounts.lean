import MarkovScattering.ParticleInternalAlgebra
import Mathlib.Data.Finite.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two return probabilities identify the sizes of the decoded factors. -/

namespace MarkovScattering.ParticleInternalAlgebra

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Left-only exchange fixes exactly the pairs that share their left entry. -/
theorem left_return_count :
    returnCount (fun p : Pair (A × B) => swapLeft p.1 p.2) =
      Fintype.card A * Fintype.card B ^ 2 := by
  let e : {p : Pair (A × B) // swapLeft p.1 p.2 = p} ≃ A × B × B :=
    { toFun := fun p => (p.1.1.1, p.1.1.2, p.1.2.2)
      invFun := fun x => ⟨((x.1, x.2.1), (x.1, x.2.2)), rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, h⟩
        have he : a' = a := congrArg (fun p : Pair (A × B) => p.1.1) h
        subst a'
        rfl
      right_inv := fun _ => rfl }
  unfold returnCount
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp [pow_two]

/-- Right-only exchange fixes exactly the pairs that share their right entry. -/
theorem right_return_count :
    returnCount (fun p : Pair (A × B) => swapRight p.1 p.2) =
      Fintype.card A ^ 2 * Fintype.card B := by
  let e : {p : Pair (A × B) // swapRight p.1 p.2 = p} ≃ A × A × B :=
    { toFun := fun p => (p.1.1.1, p.1.2.1, p.1.1.2)
      invFun := fun x => ⟨((x.1, x.2.2), (x.2.1, x.2.2)), rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, h⟩
        have he : b' = b := congrArg (fun p : Pair (A × B) => p.1.2) h
        subst b'
        rfl
      right_inv := fun _ => rfl }
  unfold returnCount
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp [pow_two, mul_assoc]

/-- Return probabilities (1/2) and (1/3) for the two partial exchanges,
stated by cross multiplication over the uniform pair preparations,
identify the respective factor sizes. -/
theorem factor_sizes_of_return_probabilities [Nonempty A] [Nonempty B]
    (hl : 2 * returnCount (fun p : Pair (A × B) => swapLeft p.1 p.2) =
      (Fintype.card A * Fintype.card B)^2)
    (hr : 3 * returnCount (fun p : Pair (A × B) => swapRight p.1 p.2) =
      (Fintype.card A * Fintype.card B)^2) :
    Fintype.card A = 2 ∧ Fintype.card B = 3 := by
  rw [left_return_count] at hl
  rw [right_return_count] at hr
  constructor
  · symm
    apply Nat.eq_of_mul_eq_mul_right (m := Fintype.card A * Fintype.card B ^ 2) (by positivity)
    calc
      _ = (Fintype.card A * Fintype.card B)^2 := hl
      _ = _ := by ring
  · symm
    apply Nat.eq_of_mul_eq_mul_right (m := Fintype.card A ^ 2 * Fintype.card B) (by positivity)
    calc
      _ = (Fintype.card A * Fintype.card B)^2 := hr
      _ = _ := by ring

/-- Reindexing preparations does not change the number of fixed pairs. -/
theorem returnCount_congr {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (e : U ≃ V) (f : U → U) (g : V → V) (semi : ∀ x, e (f x) = g (e x)) :
    returnCount f = returnCount g := by
  let fixed : {x // f x = x} ≃ {y // g y = y} :=
    e.subtypeEquiv fun x => by
      rw [← semi x]
      exact e.injective.eq_iff.symm
  unfold returnCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr fixed

/-- The complete finite preparation test identifies both product factors and
their dimensions from the two return frequencies. -/
theorem reconstructed_factor_sizes {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (p q : Pair X → Pair X)
    (pq : ∀ z, p (q z) = z.swap) (qp : ∀ z, q (p z) = z.swap)
    (diag : ∀ x, p (x, x) = (x, x))
    (overlap : ∀ z, on12 p (on23 q z) = on23 q (on12 p z))
    (retP : 2 * returnCount p = Fintype.card X ^ 2)
    (retQ : 3 * returnCount q = Fintype.card X ^ 2) :
    Nat.card (Column (firstEndpoint p)) = 2 ∧ Nat.card (Column (firstEndpoint q)) = 3 := by
  classical
  let x₀ : X := Classical.choice inferInstance
  have onto (f : X → X → X) : Function.Surjective (column f) := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩
  letI : Finite (Column (firstEndpoint p)) := Finite.of_surjective _ (onto _)
  letI : Finite (Column (firstEndpoint q)) := Finite.of_surjective _ (onto _)
  letI : Fintype (Column (firstEndpoint p)) := Fintype.ofFinite _
  letI : Fintype (Column (firstEndpoint q)) := Fintype.ofFinite _
  letI : Nonempty (Column (firstEndpoint p)) := ⟨column _ x₀⟩
  letI : Nonempty (Column (firstEndpoint q)) := ⟨column _ x₀⟩
  obtain ⟨frame, hp, hq⟩ := reconstruct_partial_exchange p q pq qp diag overlap
  let pairFrame := Equiv.prodCongr frame frame
  have hP := returnCount_congr pairFrame p (fun z => swapLeft z.1 z.2) (fun z => hp z.1 z.2)
  have hQ := returnCount_congr pairFrame q (fun z => swapRight z.1 z.2) (fun z => hq z.1 z.2)
  have hcard := Fintype.card_congr frame
  rw [Fintype.card_prod] at hcard
  rw [hP, hcard] at retP
  rw [hQ, hcard] at retQ
  simpa [Nat.card_eq_fintype_card] using factor_sizes_of_return_probabilities retP retQ

end MarkovScattering.ParticleInternalAlgebra
