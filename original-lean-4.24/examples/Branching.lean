import MarkovScattering
import Mathlib.Algebra.Field.Rat

/-! A four-vertex star. Removing its centre gives three independent leaves.
Its slack counts the edges with exactly one endpoint in the chosen set. -/

open MarkovScattering

namespace BranchingExample

private def star : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ (a = 0 ∨ b = 0)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

private instance : DecidableRel star.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a = 0 ∨ b = 0)))

private def cut (S : Finset (Fin 4)) : ℚ :=
  (({1, 2, 3} : Finset (Fin 4)).filter fun leaf => decide (0 ∈ S) ≠ decide (leaf ∈ S)).card

/-- An independent calculation with all 24 orders of the four named vertices. -/
private def exhaustive (D : Finset (Fin 4) → ℚ) : ℚ :=
  (([0, 1, 2, 3] : List (Fin 4)).permutations.map fun l => orderWeight D l.tail).sum

/-- The hypotheses of the general theorem hold for this specific cut weight. -/
example : rootDeletionEval star cut Finset.univ = rootOrderSum cut Finset.univ := by
  apply rootDeletionEval_eq_rootOrderSum
  · unfold AdditiveOn Separated
    decide +kernel
  · decide +kernel

#guard cut Finset.univ == 0
#guard decidableComponents star (Finset.univ.erase 0) == {{1}, {2}, {3}}
#guard exhaustive cut == 8
#guard rootDeletionEval star cut Finset.univ == exhaustive cut

/-- Changing only the slack of two disconnected leaves violates additivity. -/
private def changedCut (S : Finset (Fin 4)) : ℚ :=
  if S = {1, 2} then cut S + 1 else cut S

#guard changedCut {1, 2} != changedCut {1} + changedCut {2}
#guard rootDeletionEval star changedCut Finset.univ == 8
#guard exhaustive changedCut == 68 / 9

#eval s!"Edge-cut weights give {rootDeletionEval star cut Finset.univ} by deletion and {exhaustive cut} over 24 orders."
#eval s!"Changing the disconnected pair gives {rootDeletionEval star changedCut Finset.univ} by deletion and {exhaustive changedCut} over 24 orders."

end BranchingExample
