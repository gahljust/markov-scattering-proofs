import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Algebraic identities for the same-mode return inverse. The real
reversible case uses its positive stationary inner product; conjugation by
the square root of that metric places it in these Euclidean coordinates. -/

namespace MarkovScattering.ParticleSpecies

open Matrix
open scoped Matrix ComplexOrder

variable {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

omit [DecidableEq X] in
/-- If the measured span is invariant, its Gram matrix and the signed
single-insertion readings recover the operator in the original port basis. -/
theorem recover_mark_coordinates (E : Matrix X V ℂ) (T : Matrix X X ℂ)
    (B inverseGram : Matrix V V ℂ) (hT : T * E = E * B)
    (hG : inverseGram * (Eᴴ * E) = 1) :
    inverseGram * (Eᴴ * T * E) = B := by
  calc
    _ = inverseGram * (Eᴴ * (T * E)) := by rw [Matrix.mul_assoc Eᴴ T E]
    _ = inverseGram * (Eᴴ * (E * B)) := by rw [hT]
    _ = (inverseGram * (Eᴴ * E)) * B := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hG, one_mul]

/-- The additional two-insertion reading minus the square of the compressed
single-insertion reading is the Gram matrix of all undetected exits. -/
theorem compression_square_gap (E : Matrix X V ℂ) (T : Matrix X X ℂ)
    (hE : Eᴴ * E = 1) (hT : T.IsHermitian) :
    let leakage := (1 - E * Eᴴ) * T * E
    Eᴴ * (T * T) * E - (Eᴴ * T * E) * (Eᴴ * T * E) = leakageᴴ * leakage := by
  let Q : Matrix X X ℂ := 1 - E * Eᴴ
  have hQ : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQ2 : Q * Q = Q := by
    have hP : (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
      calc
        _ = (E * (Eᴴ * E)) * Eᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE, Matrix.mul_one]
    dsimp only [Q]
    rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  change _ = (Q * T * E)ᴴ * (Q * T * E)
  calc
    _ = Eᴴ * T * Q * T * E := by
      dsimp only [Q]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    _ = (Q * T * E)ᴴ * (Q * T * E) := by
      simp only [Matrix.conjTranspose_mul, hQ, hT.eq]
      calc
        _ = Eᴴ * (T * (Q*Q) * T) * E := by rw [hQ2]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]

/-- Equality of the two readings holds exactly when the mark keeps the
whole measured subspace invariant. This certifies closure of a mark
against hidden degenerate directions, without picking eigenvectors. -/
theorem compression_square_eq_iff_invariant (E : Matrix X V ℂ) (T : Matrix X X ℂ)
    (hE : Eᴴ * E = 1) (hT : T.IsHermitian) :
    Eᴴ * (T * T) * E = (Eᴴ * T * E) * (Eᴴ * T * E) ↔
      T * E = E * (Eᴴ * T * E) := by
  rw [← sub_eq_zero, compression_square_gap E T hE hT, Matrix.conjTranspose_mul_self_eq_zero]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero]
  simp only [Matrix.mul_assoc]


omit [DecidableEq X] [DecidableEq V] in
/-- Two spectral projections may be inserted on the very same marked
operator. Their intertwiners recover the transition block even if the mark
does not preserve the visible subspace or commutes with neither pole. -/
theorem recover_marked_spectral_block (E : Matrix X V ℂ)
    (leftOp mark rightOp : Matrix X X ℂ) (leftBlock rightBlock : Matrix V V ℂ)
    (hleft : leftOp.IsHermitian)
    (hL : leftOp * E = E * leftBlock) (hR : rightOp * E = E * rightBlock) :
    Eᴴ * (leftOp * mark * rightOp) * E =
      leftBlockᴴ * (Eᴴ * mark * E) * rightBlock := by
  have hL' : Eᴴ * leftOp = leftBlockᴴ * Eᴴ := by
    have h := congrArg Matrix.conjTranspose hL
    simpa only [Matrix.conjTranspose_mul, hleft.eq] using h
  calc
    _ = (Eᴴ * leftOp) * mark * (rightOp * E) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hL', hR]; simp only [Matrix.mul_assoc]

end MarkovScattering.ParticleSpecies
