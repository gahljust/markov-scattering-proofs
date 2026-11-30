import MarkovScattering.ParticleInternalAlgebra
import MarkovScattering.ParticleStochasticDet

/-!
The endpoint product reconstruction applies directly to finite stochastic
matrices. A stochastic pair product equal to full exchange forces both
factors to be deterministic. Triple lifts preserve the same endpoints.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleInternalAlgebra

variable {U X : Type*} [Fintype U] [DecidableEq U]

/-- A deterministic update in the row convention. -/
def endpointKernel (f : U → U) : Matrix U U ℝ :=
  fun x y => if f x = y then 1 else 0

omit [Fintype U] in
theorem endpointKernel_injective : Function.Injective (@endpointKernel U _ ) := by
  intro p q h
  funext x
  have he := congrArg (fun M : Matrix U U ℝ => M x (p x)) h
  by_contra hn
  simp [endpointKernel, Ne.symm hn] at he

theorem endpointKernel_mul (f g : U → U) :
    endpointKernel f * endpointKernel g = endpointKernel (g ∘ f) := by
  ext x y
  simp only [Matrix.mul_apply, endpointKernel, ite_mul, zero_mul, one_mul, Function.comp_apply]
  simp

private theorem abs_det_endpointPerm (p : Equiv.Perm U) :
    |(endpointKernel p).det| = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_eq_single p]
  · have h : (∏ i, endpointKernel p i (p i)) = 1 := by simp [endpointKernel]
    rw [h, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with he | he <;> simp [he]
  · intro σ _ different
    have hex : ∃ i, p i ≠ σ i := by
      by_contra! hn
      exact different (Equiv.ext fun i => (hn i).symm)
    obtain ⟨i, hi⟩ := hex
    have hz : (∏ x, endpointKernel p x (σ x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [endpointKernel, hi])
    rw [hz, mul_zero]
  · intro missing
    exact (missing (Finset.mem_univ _)).elim

def Stochastic (P : Matrix U U ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

/-- If two stochastic updates compose to a permutation, each update is
a permutation. -/
theorem stochastic_factors_of_permutation (P Q : Matrix U U ℝ)
    (hp : Stochastic P) (hq : Stochastic Q) (T : Equiv.Perm U)
    (hprod : P * Q = endpointKernel T) :
    ∃ p q : Equiv.Perm U, P = endpointKernel p ∧ Q = endpointKernel q := by
  have hmag : |P.det| * |Q.det| = 1 := by
    rw [← abs_mul, ← Matrix.det_mul, hprod]
    exact abs_det_endpointPerm T
  have pLe := ParticleStochasticDet.abs_det_le_one P hp.1 hp.2
  have qLe := ParticleStochasticDet.abs_det_le_one Q hq.1 hq.2
  have pEq : |P.det| = 1 := le_antisymm pLe <| calc
    1 = |P.det| * |Q.det| := hmag.symm
    _ ≤ |P.det| * 1 := mul_le_mul_of_nonneg_left qLe (abs_nonneg _)
    _ = |P.det| := mul_one _
  have qEq : |Q.det| = 1 := by rwa [pEq, one_mul] at hmag
  obtain ⟨p, ph⟩ := ParticleStochasticDet.permutation_of_abs_det_eq_one P hp.1 hp.2 pEq
  obtain ⟨q, qh⟩ := ParticleStochasticDet.permutation_of_abs_det_eq_one Q hq.1 hq.2 qEq
  exact ⟨p, q, Matrix.ext ph, Matrix.ext qh⟩

variable [Fintype X] [DecidableEq X]

def matrixOn12 (P : Matrix (Pair X) (Pair X) ℝ) : Matrix (Triple X) (Triple X) ℝ :=
  fun u v => if u.2.2 = v.2.2 then P (u.1, u.2.1) (v.1, v.2.1) else 0

def matrixOn23 (Q : Matrix (Pair X) (Pair X) ℝ) : Matrix (Triple X) (Triple X) ℝ :=
  fun u v => if u.1 = v.1 then Q u.2 v.2 else 0

omit [Fintype X] in
private theorem matrixOn12_endpointKernel (p : Pair X → Pair X) :
    matrixOn12 (endpointKernel p) = endpointKernel (on12 p) := by
  ext u v
  by_cases h : u.2.2 = v.2.2 <;> simp [matrixOn12, endpointKernel, on12, Prod.ext_iff, h]

omit [Fintype X] in
private theorem matrixOn23_endpointKernel (q : Pair X → Pair X) :
    matrixOn23 (endpointKernel q) = endpointKernel (on23 q) := by
  ext u v
  by_cases h : u.1 = v.1 <;> simp [matrixOn23, endpointKernel, on23, Prod.ext_iff, h]

/-- Exact stochastic-pair and overlapping-triple tests recover independent
partial exchanges on a product of two hidden registers. -/
theorem reconstruct_stochastic_exchange
    (P Q : Matrix (Pair X) (Pair X) ℝ) (hp : Stochastic P) (hq : Stochastic Q)
    (pq : P * Q = endpointKernel Prod.swap) (qp : Q * P = endpointKernel Prod.swap)
    (diag : ∀ x : X, P (x, x) (x, x) = 1)
    (overlap : matrixOn12 P * matrixOn23 Q = matrixOn23 Q * matrixOn12 P) :
    ∃ (p q : Equiv.Perm (Pair X))
      (frame : X ≃ Column (firstEndpoint p) × Column (firstEndpoint q)),
      P = endpointKernel p ∧ Q = endpointKernel q ∧
      (∀ x y, (frame ((p (x, y)).1), frame ((p (x, y)).2)) = swapLeft (frame x) (frame y)) ∧
      (∀ x y, (frame ((q (x, y)).1), frame ((q (x, y)).2)) = swapRight (frame x) (frame y)) := by
  obtain ⟨p, q, ph, qh⟩ := stochastic_factors_of_permutation P Q hp hq (Equiv.prodComm X X) pq
  rw [ph, qh, endpointKernel_mul] at pq
  rw [ph, qh, endpointKernel_mul] at qp
  rw [ph, qh, matrixOn12_endpointKernel, matrixOn23_endpointKernel, endpointKernel_mul,
    endpointKernel_mul] at overlap
  have hdiag (x : X) : p (x, x) = (x, x) := by
    have h := diag x
    rw [ph] at h
    by_contra hn
    simp [endpointKernel, hn] at h
  obtain ⟨frame, hf, hg⟩ := reconstruct_partial_exchange p q
    (congrFun (endpointKernel_injective qp)) (congrFun (endpointKernel_injective pq)) hdiag
    (fun z => (congrFun (endpointKernel_injective overlap) z).symm)
  exact ⟨p, q, frame, ph, qh, hf, hg⟩

end MarkovScattering.ParticleInternalAlgebra
