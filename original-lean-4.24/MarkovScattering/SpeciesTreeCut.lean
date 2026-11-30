import MarkovScattering.SpeciesTreeMarkov
import Mathlib.Data.Matrix.Mul

/-! Cutting an internal line exposes a matrix contraction between two
independently constructed currents. The coefficient of a simple propagator
pole is computed from the propagator numerator and these two currents. -/

namespace MarkovScattering.SpeciesTree

open WordPlanarTrees Matrix

noncomputable section

variable {m : ℕ} {A : Type*} [Fintype A]

/-- A specified subtree occurrence, with its ordered siblings. -/
inductive Context (m : ℕ)
  | hole
  | left (j : Fin m) (holeBranch : Context m) (right : Tree m)
  | right (j : Fin m) (left : Tree m) (holeBranch : Context m)

def Context.plug : Context m → Tree m → Tree m
  | .hole, H => H
  | .left j P R, H => .node j (P.plug H) R
  | .right j L P, H => .node j L (P.plug H)

def Context.offset : Context m → ℕ → ℕ
  | .hole, i => i
  | .left _ P _, i => P.offset i
  | .right _ L P, i => P.offset (i+L.tips)

def leftTensor (d : LocalData m A) (j : Fin m) (L R : Tree m) (i : ℕ) : Matrix A A ℂ :=
  fun a b => ∑ c, d.vertex j L.gaps R.gaps a b c * branchCurrent d R (i+L.tips) c

def rightTensor (d : LocalData m A) (j : Fin m) (L R : Tree m) (i : ℕ) : Matrix A A ℂ :=
  fun a c => ∑ b, d.vertex j L.gaps R.gaps a b c * branchCurrent d L i b

theorem diagramCurrent_leftTensor (d : LocalData m A) (j : Fin m) (L R : Tree m) (i : ℕ) :
    diagramCurrent d (.node j L R) i = leftTensor d j L R i *ᵥ branchCurrent d L i := by
  funext a
  rw [diagramCurrent_node]
  simp only [Matrix.mulVec,dotProduct,leftTensor,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem diagramCurrent_rightTensor (d : LocalData m A) (j : Fin m) (L R : Tree m) (i : ℕ) :
    diagramCurrent d (.node j L R) i = rightTensor d j L R i *ᵥ branchCurrent d R (i+L.tips) := by
  funext a
  rw [diagramCurrent_node,Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,rightTensor,Finset.sum_mul]

theorem branchCurrent_propagator (d : LocalData m A) (j : Fin m) (L R : Tree m) (i : ℕ) :
    branchCurrent d (.node j L R) i =
      (Matrix.of (d.propagator (WordPlanarTrees.Tree.node j L R).gaps)) *ᵥ
        diagramCurrent d (.node j L R) i := by
  funext a
  exact branchCurrent_node d j L R i a

variable [DecidableEq A]

/-- Outside of the hole, propagate and contract the original local data.
The matrix does not insert the hole's own propagator or evaluate its vertices. -/
def attachedContext (d : LocalData m A) : Context m → Tree m → ℕ → Matrix A A ℂ
  | .hole, _, _ => 1
  | .left j P R, H, i =>
    (Matrix.of (d.propagator (WordPlanarTrees.Tree.node j (P.plug H) R).gaps)) *
      (leftTensor d j (P.plug H) R i * attachedContext d P H i)
  | .right j L P, H, i =>
    (Matrix.of (d.propagator (WordPlanarTrees.Tree.node j L (P.plug H)).gaps)) *
      (rightTensor d j L (P.plug H) i * attachedContext d P H (i+L.tips))

def amputatedContext (d : LocalData m A) (C : Context m) (H : Tree m) (i : ℕ) : Matrix A A ℂ :=
  match C with
  | .hole => 1
  | .left j P R => leftTensor d j (P.plug H) R i * attachedContext d P H i
  | .right j L P => rightTensor d j L (P.plug H) i * attachedContext d P H (i+L.tips)

theorem attachedContext_mulVec (d : LocalData m A) (C : Context m) (H : Tree m) (i : ℕ) :
    attachedContext d C H i *ᵥ branchCurrent d H (C.offset i) =
      branchCurrent d (C.plug H) i := by
  induction C generalizing i with
  | hole => simp [attachedContext,Context.offset,Context.plug]
  | left j P R ih =>
    simp only [attachedContext,Context.plug,Context.offset,← Matrix.mulVec_mulVec,ih]
    rw [← diagramCurrent_leftTensor,← branchCurrent_propagator]
  | right j L P ih =>
    simp only [attachedContext,Context.plug,Context.offset,← Matrix.mulVec_mulVec,ih]
    rw [← diagramCurrent_rightTensor,← branchCurrent_propagator]

theorem amputatedContext_mulVec (d : LocalData m A) (C : Context m) (H : Tree m) (i : ℕ)
    (hC : C ≠ .hole) :
    amputatedContext d C H i *ᵥ branchCurrent d H (C.offset i) =
      diagramCurrent d (C.plug H) i := by
  cases C with
  | hole => exact (hC rfl).elim
  | left j P R =>
    simp only [amputatedContext,Context.plug,Context.offset,← Matrix.mulVec_mulVec,attachedContext_mulVec]
    exact (diagramCurrent_leftTensor d j (P.plug H) R i).symm
  | right j L P =>
    simp only [amputatedContext,Context.plug,Context.offset,← Matrix.mulVec_mulVec,attachedContext_mulVec]
    exact (diagramCurrent_rightTensor d j L (P.plug H) i).symm

/-- The cut of any internal node contracts the two lower tensor currents
with the original internal-line matrix. -/
theorem diagramCurrent_internalCut (d : LocalData m A) (C : Context m) (hC : C ≠ .hole)
    (j : Fin m) (L R : Tree m) (i : ℕ) :
    let H : Tree m := .node j L R
    diagramCurrent d (C.plug H) i =
      amputatedContext d C H i *ᵥ
        ((Matrix.of (d.propagator H.gaps)) *ᵥ diagramCurrent d H (C.offset i)) := by
  dsimp only
  rw [← branchCurrent_propagator,amputatedContext_mulVec _ _ _ _ hC]

/-- Replace just the cut matrix by a specified function. This permits
isolating a pole even if other channels had coincident numerical values. -/
def cutReplacement (d : LocalData m A) (C : Context m) (H : Tree m) (i : ℕ)
    (P : Matrix A A ℂ) : A → ℂ :=
  amputatedContext d C H i *ᵥ (P *ᵥ diagramCurrent d H (C.offset i))

theorem cutReplacement_simplePole (d : LocalData m A) (C : Context m) (H : Tree m)
    (i : ℕ) (N : Matrix A A ℂ) (z : ℂ) (hz : z ≠ 0) :
    z • cutReplacement d C H i (z⁻¹ • N) = cutReplacement d C H i N := by
  unfold cutReplacement
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hz,one_smul]

end
end MarkovScattering.SpeciesTree
