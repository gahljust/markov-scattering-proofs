import Definitions.Def_WorldLine

open WorldLine Matrix

theorem solution (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsLorentz A)
    (u : Sp) : (IsTimelike u → IsTimelike (A.mulVec u)) ∧
      (IsNull u → IsNull (A.mulVec u)) := by
  have quadratic (v : Sp) : mink v v = v ⬝ᵥ (etaM *ᵥ v) := by
    simp [mink, etaM, minkDiag, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ]
    ring
  have preserve : mink (A.mulVec u) (A.mulVec u) = mink u u := by
    change Aᵀ * etaM * A = etaM at hA
    rw [quadratic (A.mulVec u), quadratic u, Matrix.dotProduct_mulVec,
      Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA]
  constructor
  · intro h
    simpa only [IsTimelike, preserve] using h
  · intro h
    simpa only [IsNull, preserve] using h
