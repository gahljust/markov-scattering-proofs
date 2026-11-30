import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Part A. For a linear map `D` from a module `V` into an algebra `A` over a field with
`D v * D v = Q v` for a scalar `Q v`, the element `D v` is a unit whenever `Q v ≠ 0`, with
inverse `(Q v)⁻¹ • D v`; the map is additive, so `D (v + w) - D v = D w`, and the inverses
`S x = (Q x)⁻¹ • D x` satisfy `S (v + w) * D w * S v = S v - S (v + w)`. Summing over a list
of insertions `w₀, …, w_{n-1}` with partial sums `v + w₀ + … + w_{k-1}`, the line factors
telescope: `∑ₖ S v_{k+1} * D wₖ * S vₖ = S v₀ - S vₙ`.

Part B. The two-port chain has the four states (boost sign, weak sign), ordered
`(+,+), (+,-), (-,+), (-,-)`. The unsigned walk `U` lowers the boost port with weight `pPlus`,
raises it with weight `pMinus`, and flips the weak port with weight `m`. The four vectors
`(√pPlus, ± √pMinus) ⊗ (1, ± 1)` are eigenvectors with eigenvalues `±√(pPlus pMinus) ± m`.
`U` is singular exactly when `pPlus * pMinus = m ^ 2`; on that shell the top eigenvalue is `2 m`
with an eigenvector of positive entries, and the Doob transform of `U` by it is a stochastic
matrix. The signed operator, in which the weak flips carry the Jordan-Wigner sign of the boost
port, has square `(pPlus * pMinus - m ^ 2)` times the identity. -/

namespace MarkovScattering.SevenPortLine

open Matrix

/-! ### Part A: the inverse and the telescoping identity -/

section Clifford

variable {R A V : Type*} [Field R] [Ring A] [Algebra R A] [AddCommGroup V] [Module R V]

/-- The line factor `S x = (Q x)⁻¹ • D x`. -/
def lineFactor (D : V →ₗ[R] A) (Q : V → R) (x : V) : A := (Q x)⁻¹ • D x

variable {D : V →ₗ[R] A} {Q : V → R}

/-- S6, inverse: if `Q v ≠ 0` then `D v * S v = 1` and `S v * D v = 1`. -/
theorem mul_lineFactor (hD : ∀ v, D v * D v = algebraMap R A (Q v)) {v : V} (hv : Q v ≠ 0) :
    D v * lineFactor D Q v = 1 ∧ lineFactor D Q v * D v = 1 := by
  have h : (Q v)⁻¹ • (D v * D v) = 1 := by
    rw [hD v, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hv, map_one]
  unfold lineFactor
  constructor
  · rw [mul_smul_comm, h]
  · rw [smul_mul_assoc, h]

/-- S6: if `Q v ≠ 0` then `D v` is a unit, with inverse `(Q v)⁻¹ • D v`. -/
theorem isUnit_of_Q_ne_zero (hD : ∀ v, D v * D v = algebraMap R A (Q v)) {v : V} (hv : Q v ≠ 0) :
    IsUnit (D v) :=
  ⟨⟨D v, lineFactor D Q v, (mul_lineFactor hD hv).1, (mul_lineFactor hD hv).2⟩, rfl⟩

/-- S6: `D (v + w) - D v = D w`. -/
theorem D_add_sub (D : V →ₗ[R] A) (v w : V) : D (v + w) - D v = D w := by
  rw [map_add]; abel

/-- S6, telescoping identity: for `Q v ≠ 0` and `Q (v + w) ≠ 0`,
`S (v + w) * D w * S v = S v - S (v + w)`. -/
theorem telescoping (hD : ∀ v, D v * D v = algebraMap R A (Q v)) {v w : V}
    (hv : Q v ≠ 0) (hvw : Q (v + w) ≠ 0) :
    lineFactor D Q (v + w) * D w * lineFactor D Q v
      = lineFactor D Q v - lineFactor D Q (v + w) := by
  obtain ⟨h1, _⟩ := mul_lineFactor hD hv
  obtain ⟨_, h4⟩ := mul_lineFactor hD hvw
  rw [← D_add_sub D v w, mul_sub, sub_mul, h4, one_mul, mul_assoc, h1, mul_one]

/-- S6, a line with `n` insertions `w 0, …, w (n-1)`: with partial sums
`v + w 0 + ⋯ + w (k-1)`, all with `Q ≠ 0`, the line factors telescope:
`∑ₖ S v_{k+1} * D (w k) * S v_k = S v₀ - S v_n`. -/
theorem line_telescoping (hD : ∀ v, D v * D v = algebraMap R A (Q v)) (v : V) (w : ℕ → V)
    (n : ℕ) (hQ : ∀ k ≤ n, Q (v + ∑ i ∈ Finset.range k, w i) ≠ 0) :
    ∑ k ∈ Finset.range n,
        lineFactor D Q (v + ∑ i ∈ Finset.range (k + 1), w i) * D (w k)
          * lineFactor D Q (v + ∑ i ∈ Finset.range k, w i)
      = lineFactor D Q v - lineFactor D Q (v + ∑ i ∈ Finset.range n, w i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk => hQ k (Nat.le_succ_of_le hk))
    have hn := hQ n (Nat.le_succ n)
    have hn1 := hQ (n + 1) le_rfl
    have e : v + ∑ i ∈ Finset.range (n + 1), w i = v + ∑ i ∈ Finset.range n, w i + w n := by
      rw [Finset.sum_range_succ, add_assoc]
    rw [e] at hn1
    have step := telescoping hD (w := w n) hn hn1
    rw [Finset.sum_range_succ, ih', e, step]
    abel

end Clifford

/-! ### Part B: the two-port chain -/

section Chain

/-- The unsigned walk on the states `(+,+), (+,-), (-,+), (-,-)` of (boost, weak): row `i`
lists the weights of the moves out of state `i`. -/
def unsignedWalk (pPlus pMinus m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, m, pPlus, 0;
     m, 0, 0, pPlus;
     pMinus, 0, 0, m;
     0, pMinus, m, 0]

/-- The signed operator: the weak flips carry the sign `+1` for boost `+` and `-1` for boost `-`
(the Jordan-Wigner sign of the boost port); the weak port lowers with weight `-m` and raises with
weight `m`. -/
def signedWalk (pPlus pMinus m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -m, pPlus, 0;
     m, 0, 0, pPlus;
     pMinus, 0, 0, m;
     0, pMinus, -m, 0]

/-- The vector `(√pPlus, s₁ √pMinus) ⊗ (1, s₂)`. -/
noncomputable def eigVec (pPlus pMinus s₁ s₂ : ℝ) : Fin 4 → ℝ :=
  ![√pPlus, √pPlus * s₂, s₁ * √pMinus, s₁ * √pMinus * s₂]

/-- A real number with square one is `1` or `-1`. -/
theorem sign_cases {s : ℝ} (h : s ^ 2 = 1) : s = 1 ∨ s = -1 := by
  have : (s - 1) * (s + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

/-- S7, spectrum: for `pPlus, pMinus ≥ 0` and signs `s₁, s₂ = ±1`, `eigVec s₁ s₂` is an
eigenvector of `U` with eigenvalue `s₁ √(pPlus pMinus) + s₂ m`; these are
`r + m, r - m, -r + m, -r - m` for `r = √(pPlus pMinus)`. -/
theorem unsignedWalk_eigen {pPlus pMinus m s₁ s₂ : ℝ} (hp : 0 ≤ pPlus) (hq : 0 ≤ pMinus)
    (h₁ : s₁ ^ 2 = 1) (h₂ : s₂ ^ 2 = 1) :
    (unsignedWalk pPlus pMinus m).mulVec (eigVec pPlus pMinus s₁ s₂)
      = (s₁ * √(pPlus * pMinus) + s₂ * m) • eigVec pPlus pMinus s₁ s₂ := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ pPlus = a ^ 2 :=
    ⟨√pPlus, Real.sqrt_nonneg _, (Real.sq_sqrt hp).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ pMinus = b ^ 2 :=
    ⟨√pMinus, Real.sqrt_nonneg _, (Real.sq_sqrt hq).symm⟩
  have hr : √(a ^ 2 * b ^ 2) = a * b := by
    rw [← mul_pow]; exact Real.sqrt_sq (mul_nonneg ha hb)
  rw [hr]
  rcases sign_cases h₁ with rfl | rfl <;> rcases sign_cases h₂ with rfl | rfl <;>
  · ext i
    fin_cases i <;>
      simp [unsignedWalk, eigVec, mulVec, dotProduct, Fin.sum_univ_four, Real.sqrt_sq ha,
        Real.sqrt_sq hb] <;> ring

/-- S7: the eigenvalue `s₁ r + s₂ m` is one of `r + m, r - m, -r + m, -r - m`. -/
theorem unsignedWalk_eigenvalues (pPlus pMinus m : ℝ) :
    (∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      s₁ * √(pPlus * pMinus) + s₂ * m ∈
        ({√(pPlus * pMinus) + m, √(pPlus * pMinus) - m,
          -√(pPlus * pMinus) + m, -√(pPlus * pMinus) - m} : Set ℝ)) := by
  intro s₁ s₂ h₁ h₂
  rcases sign_cases h₁ with rfl | rfl <;> rcases sign_cases h₂ with rfl | rfl <;>
    simp [sub_eq_add_neg]

/-- All entries of the unsigned walk are nonnegative. -/
theorem unsignedWalk_nonneg {pPlus pMinus m : ℝ} (hp : 0 ≤ pPlus) (hq : 0 ≤ pMinus) (hm : 0 ≤ m)
    (i j : Fin 4) : 0 ≤ unsignedWalk pPlus pMinus m i j := by
  fin_cases i <;> fin_cases j <;> simp [unsignedWalk] <;> assumption

/-- The determinant of the unsigned walk is `(pPlus * pMinus - m ^ 2) ^ 2`. -/
theorem unsignedWalk_det (pPlus pMinus m : ℝ) :
    (unsignedWalk pPlus pMinus m).det = (pPlus * pMinus - m ^ 2) ^ 2 := by
  simp [unsignedWalk, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- S7, zero eigenvalue: for `m > 0`, among the four eigenvalues the two that can vanish,
`r - m` and `-r + m`, vanish exactly when `pPlus * pMinus = m ^ 2`; `r + m` and `-r - m`
never vanish. -/
theorem eigenvalue_zero_iff {pPlus pMinus m : ℝ} (hp : 0 ≤ pPlus) (hq : 0 ≤ pMinus) (hm : 0 < m) :
    (√(pPlus * pMinus) - m = 0 ↔ pPlus * pMinus = m ^ 2) ∧
    (-√(pPlus * pMinus) + m = 0 ↔ pPlus * pMinus = m ^ 2) ∧
    √(pPlus * pMinus) + m ≠ 0 ∧ -√(pPlus * pMinus) - m ≠ 0 := by
  have h0 : 0 ≤ pPlus * pMinus := mul_nonneg hp hq
  have hs := Real.sqrt_nonneg (pPlus * pMinus)
  have key : √(pPlus * pMinus) = m ↔ pPlus * pMinus = m ^ 2 := by
    constructor
    · intro h; rw [← h, Real.sq_sqrt h0]
    · intro h; rw [h, Real.sqrt_sq hm.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_zero]; exact key
  · rw [← key]; constructor <;> intro h <;> linarith
  · intro h; linarith
  · intro h; linarith

/-- S7, zero mode exactly on the shell: for `m > 0` and `pPlus, pMinus ≥ 0`, the unsigned walk
has a nonzero null vector exactly when `pPlus * pMinus = m ^ 2`. -/
theorem unsignedWalk_singular_iff (pPlus pMinus m : ℝ) :
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ (unsignedWalk pPlus pMinus m).mulVec v = 0)
      ↔ pPlus * pMinus = m ^ 2 := by
  rw [Matrix.exists_mulVec_eq_zero_iff, unsignedWalk_det]
  constructor
  · intro h; have := pow_eq_zero_iff (two_ne_zero) |>.mp h; linarith
  · intro h; rw [h]; simp

/-- S7, on the shell: the eigenvalue `r + m` equals `2 m`, and the eigenvector
`(√pPlus, √pMinus) ⊗ (1, 1)` has all entries positive and is an eigenvector for `2 m`. -/
theorem shell_perron {pPlus pMinus m : ℝ} (hp : 0 < pPlus) (hq : 0 < pMinus) (hm : 0 < m)
    (hshell : pPlus * pMinus = m ^ 2) :
    √(pPlus * pMinus) + m = 2 * m ∧ (∀ i, 0 < eigVec pPlus pMinus 1 1 i) ∧
      (unsignedWalk pPlus pMinus m).mulVec (eigVec pPlus pMinus 1 1)
        = (2 * m) • eigVec pPlus pMinus 1 1 := by
  have hr : √(pPlus * pMinus) = m := by rw [hshell, Real.sqrt_sq hm.le]
  refine ⟨by rw [hr]; ring, ?_, ?_⟩
  · intro i
    have h1 := Real.sqrt_pos.mpr hp
    have h2 := Real.sqrt_pos.mpr hq
    fin_cases i <;> simp [eigVec, h1, h2]
  · have := unsignedWalk_eigen (m := m) (s₁ := 1) (s₂ := 1) hp.le hq.le (by norm_num) (by norm_num)
    rw [hr] at this
    rw [this]; congr 1; ring

/-- S7, signed operator: its square is `(pPlus * pMinus - m ^ 2)` times the identity. -/
theorem signedWalk_sq (pPlus pMinus m : ℝ) :
    signedWalk pPlus pMinus m * signedWalk pPlus pMinus m
      = (pPlus * pMinus - m ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedWalk, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The Doob transform of the unsigned walk by the vector `eigVec pPlus pMinus 1 1`:
`K i j = U i j * h j / (2 m * h i)`. -/
noncomputable def doobKernel (pPlus pMinus m : ℝ) (i j : Fin 4) : ℝ :=
  unsignedWalk pPlus pMinus m i j * eigVec pPlus pMinus 1 1 j
    / (2 * m * eigVec pPlus pMinus 1 1 i)

/-- S7, Doob transform: on the shell the transform is a stochastic matrix, with nonnegative
entries and rows summing to one. -/
theorem doobKernel_stochastic {pPlus pMinus m : ℝ} (hp : 0 < pPlus) (hq : 0 < pMinus)
    (hm : 0 < m) (hshell : pPlus * pMinus = m ^ 2) :
    (∀ i j, 0 ≤ doobKernel pPlus pMinus m i j) ∧ ∀ i, ∑ j, doobKernel pPlus pMinus m i j = 1 := by
  obtain ⟨_, hpos, heig⟩ := shell_perron hp hq hm hshell
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold doobKernel
    exact div_nonneg (mul_nonneg (unsignedWalk_nonneg hp.le hq.le hm.le i j) (hpos j).le)
      (mul_nonneg (by positivity) (hpos i).le)
  · have hi := hpos i
    have hrow := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    unfold doobKernel
    rw [← Finset.sum_div, hrow]
    field_simp

end Chain

end MarkovScattering.SevenPortLine
