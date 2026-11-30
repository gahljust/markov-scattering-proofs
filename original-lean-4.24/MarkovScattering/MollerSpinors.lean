import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic

/-! Two-spinors and the rates as pairing weights.

A two-spinor is a function `Fin 2 → ℂ`.  Its real four-vector is
`p^μ(λ) = λ† σ^μ λ` with the Pauli matrices `σ^μ` (`σ^0` the identity).  The vector is
real, has `p^0 = |λ|² ≥ 0` and is null.  For two spinors the Minkowski product (signature
`+ - - -`) is `p(λ)·p(λ') = 2 |ε(λ,λ')|²`, where `ε(a,b) = a₁b₂ - a₂b₁`; in the
normalisation of the paper this reads `2 p·p' = 4 |ε|²`.  The identity rests on the Pauli
completeness relation.  Under a complex 2 × 2 matrix `G`, `ε(Ga,Gb) = det G · ε(a,b)`, so
`SL(2,ℂ)` leaves every pairing and every Minkowski product unchanged.  For four legs with
`p₁ + p₂ = p₃ + p₄` the Mandelstam variables `s = 2p₁·p₂`, `t = -2p₁·p₃`, `u = -2p₁·p₄`
satisfy `s + t + u = 0`, `s ≥ 0`, `t, u ≤ 0`, and `s`, `-t`, `-u` are `4 |ε|²` of the
pairings of the legs; the rates `-t`, `-u` of the three-state chain are therefore
nonnegative on every physical configuration and are the pairing weights of the legs. -/

namespace MarkovScattering.MollerSpinors

open Complex

noncomputable section

/-- A two-spinor. -/
abbrev Spinor := Fin 2 → ℂ

/-- The Pauli matrices `σ^μ`, `μ = 0,1,2,3`, with `σ^0` the identity. -/
def sigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The complex number `λ† σ^μ λ`. -/
def form (a b : Spinor) (μ : Fin 4) : ℂ := star a ⬝ᵥ (sigma μ).mulVec b

/-- The real four-vector `p^μ(λ) = λ† σ^μ λ`. -/
def p (l : Spinor) (μ : Fin 4) : ℝ := (form l l μ).re

/-- The Minkowski product with signature `(+,-,-,-)`. -/
def mink (v w : Fin 4 → ℝ) : ℝ := v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3

/-- The metric signs `(+,-,-,-)`. -/
def metric (μ : Fin 4) : ℝ := if μ = 0 then 1 else -1

/-- The pairing `ε(a,b) = a₁b₂ - a₂b₁`. -/
def eps (a b : Spinor) : ℂ := a 0 * b 1 - a 1 * b 0

/-- The antisymmetric symbol `ε_{12} = 1`. -/
def epsSymbol : Fin 2 → Fin 2 → ℂ := ![![0, 1], ![-1, 0]]

lemma form_zero (a b : Spinor) :
    form a b 0 = star (a 0) * b 0 + star (a 1) * b 1 := by
  simp [form, sigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma form_one (a b : Spinor) :
    form a b 1 = star (a 0) * b 1 + star (a 1) * b 0 := by
  simp [form, sigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma form_two (a b : Spinor) :
    form a b 2 = -(star (a 0) * (Complex.I * b 1)) + star (a 1) * (Complex.I * b 0) := by
  simp [form, sigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma form_three (a b : Spinor) :
    form a b 3 = star (a 0) * b 0 - star (a 1) * b 1 := by
  simp [form, sigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

lemma p_zero (l : Spinor) : p l 0 = (l 0).re ^ 2 + (l 0).im ^ 2 + (l 1).re ^ 2 + (l 1).im ^ 2 := by
  simp [p, form_zero]; ring

lemma p_one (l : Spinor) :
    p l 1 = 2 * ((l 0).re * (l 1).re + (l 0).im * (l 1).im) := by
  simp [p, form_one]; ring

lemma p_two (l : Spinor) :
    p l 2 = 2 * ((l 0).re * (l 1).im - (l 0).im * (l 1).re) := by
  simp [p, form_two]; ring

lemma p_three (l : Spinor) :
    p l 3 = (l 0).re ^ 2 + (l 0).im ^ 2 - (l 1).re ^ 2 - (l 1).im ^ 2 := by
  simp [p, form_three]; ring

/-- The four-vector of a spinor is real: `λ† σ^μ λ` has zero imaginary part. -/
theorem form_im_self (l : Spinor) (μ : Fin 4) : (form l l μ).im = 0 := by
  fin_cases μ
  · simp [form_zero]; ring
  · simp [form_one]; ring
  · simp [form_two]; ring
  · simp [form_three]; ring

/-- Statement 1 (Theorem 3): `p^μ(λ)` is the real part and equals `λ† σ^μ λ`. -/
theorem form_eq_p (l : Spinor) (μ : Fin 4) : form l l μ = (p l μ : ℂ) := by
  apply Complex.ext
  · simp [p]
  · simp [form_im_self]

/-- Statement 1 (Theorem 3): `p^0(λ) = |λ|² ≥ 0`. -/
theorem p_zero_eq_normSq (l : Spinor) : p l 0 = Complex.normSq (l 0) + Complex.normSq (l 1) := by
  rw [p_zero, Complex.normSq_apply, Complex.normSq_apply]; ring

theorem p_zero_nonneg (l : Spinor) : 0 ≤ p l 0 := by
  rw [p_zero_eq_normSq]; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- Statement 1 (Theorem 3): `p(λ)` is null. -/
theorem p_null (l : Spinor) : mink (p l) (p l) = 0 := by
  simp only [mink, p_zero, p_one, p_two, p_three]; ring

lemma normSq_eps (a b : Spinor) : Complex.normSq (eps a b) =
    ((a 0).re * (b 1).re - (a 0).im * (b 1).im - (a 1).re * (b 0).re + (a 1).im * (b 0).im) ^ 2 +
    ((a 0).re * (b 1).im + (a 0).im * (b 1).re - (a 1).re * (b 0).im - (a 1).im * (b 0).re) ^ 2 := by
  simp [eps, Complex.normSq_apply]; ring

/-- Statement 2 (Theorem 3): `p(λ)·p(λ') = 2 |ε(λ,λ')|²`.  In the paper's form, with
`p = λ† σ λ`: `2 p·p' = 4 |ε|²`. -/
theorem mink_p (a b : Spinor) : mink (p a) (p b) = 2 * Complex.normSq (eps a b) := by
  rw [normSq_eps]
  simp only [mink, p_zero, p_one, p_two, p_three]; ring

/-- Statement 2 in the paper's normalisation: `2 p·p' = 4 |ε|²`. -/
theorem two_mink_p (a b : Spinor) : 2 * mink (p a) (p b) = 4 * Complex.normSq (eps a b) := by
  rw [mink_p]; ring

/-- Statement 3: Pauli completeness with the metric signs,
`∑_μ g_μ σ^μ_{ij} σ^μ_{kl} = 2 ε_{ik} ε_{jl}`, equivalently `2(δ_{ij}δ_{kl} - δ_{il}δ_{kj})`. -/
theorem completeness (i j k l : Fin 2) :
    ∑ μ : Fin 4, (metric μ : ℂ) * sigma μ i j * sigma μ k l = 2 * epsSymbol i k * epsSymbol j l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [metric, sigma, epsSymbol, Fin.sum_univ_four] <;> norm_num

/-- The same completeness relation in Kronecker form. -/
theorem completeness_delta (i j k l : Fin 2) :
    ∑ μ : Fin 4, (metric μ : ℂ) * sigma μ i j * sigma μ k l =
      2 * ((if i = j then 1 else 0) * (if k = l then 1 else 0) -
        (if i = l then 1 else 0) * (if k = j then 1 else 0)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [metric, sigma, Fin.sum_univ_four] <;> norm_num

/-- Statement 4: `ε(Ga, Gb) = det G · ε(a,b)`. -/
theorem eps_mulVec (G : Matrix (Fin 2) (Fin 2) ℂ) (a b : Spinor) :
    eps (G.mulVec a) (G.mulVec b) = G.det * eps a b := by
  simp [eps, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- Statement 4: `p(Gλ)·p(Gλ') = |det G|² p(λ)·p(λ')`. -/
theorem mink_p_mulVec (G : Matrix (Fin 2) (Fin 2) ℂ) (a b : Spinor) :
    mink (p (G.mulVec a)) (p (G.mulVec b)) = Complex.normSq G.det * mink (p a) (p b) := by
  rw [mink_p, mink_p, eps_mulVec, map_mul]; ring

/-- Statement 4: for `det G = 1` the pairing is unchanged. -/
theorem eps_mulVec_of_det_eq_one (G : Matrix (Fin 2) (Fin 2) ℂ) (h : G.det = 1) (a b : Spinor) :
    eps (G.mulVec a) (G.mulVec b) = eps a b := by
  rw [eps_mulVec, h, one_mul]

/-- Statement 4: for `det G = 1` the Minkowski product is unchanged. -/
theorem mink_p_mulVec_of_det_eq_one (G : Matrix (Fin 2) (Fin 2) ℂ) (h : G.det = 1)
    (a b : Spinor) : mink (p (G.mulVec a)) (p (G.mulVec b)) = mink (p a) (p b) := by
  rw [mink_p_mulVec, h]; simp

/-! ### Four legs -/

section FourLegs

variable (l₁ l₂ l₃ l₄ : Spinor)

/-- Mandelstam `s = 2 p₁·p₂`. -/
def mandS : ℝ := 2 * mink (p l₁) (p l₂)
/-- Mandelstam `t = -2 p₁·p₃`. -/
def mandT : ℝ := -2 * mink (p l₁) (p l₃)
/-- Mandelstam `u = -2 p₁·p₄`. -/
def mandU : ℝ := -2 * mink (p l₁) (p l₄)

variable {l₁ l₂ l₃ l₄}

/-- Momentum conservation `p₁ + p₂ = p₃ + p₄`, componentwise. -/
def Conserved (l₁ l₂ l₃ l₄ : Spinor) : Prop := ∀ μ, p l₁ μ + p l₂ μ = p l₃ μ + p l₄ μ

lemma mink_comm (v w : Fin 4 → ℝ) : mink v w = mink w v := by simp [mink]; ring

/-- Statement 5: `p₁·p₂ = p₃·p₄`. -/
theorem mink_12_eq_34 (h : Conserved l₁ l₂ l₃ l₄) : mink (p l₁) (p l₂) = mink (p l₃) (p l₄) := by
  have e4 : ∀ μ, p l₄ μ = p l₁ μ + p l₂ μ - p l₃ μ := fun μ => by linarith [h μ]
  have n4 := p_null l₄
  have n1 := p_null l₁
  have n2 := p_null l₂
  have n3 := p_null l₃
  simp only [mink, e4] at n4 ⊢
  simp only [mink] at n1 n2 n3
  linarith

/-- Statement 5: `p₁·p₃ = p₂·p₄`. -/
theorem mink_13_eq_24 (h : Conserved l₁ l₂ l₃ l₄) : mink (p l₁) (p l₃) = mink (p l₂) (p l₄) := by
  have e4 : ∀ μ, p l₄ μ = p l₁ μ + p l₂ μ - p l₃ μ := fun μ => by linarith [h μ]
  have n4 := p_null l₄
  have n1 := p_null l₁
  have n2 := p_null l₂
  have n3 := p_null l₃
  simp only [mink, e4] at n4 ⊢
  simp only [mink] at n1 n2 n3
  linarith

/-- Statement 5: `p₁·p₄ = p₂·p₃`. -/
theorem mink_14_eq_23 (h : Conserved l₁ l₂ l₃ l₄) : mink (p l₁) (p l₄) = mink (p l₂) (p l₃) := by
  have e4 : ∀ μ, p l₄ μ = p l₁ μ + p l₂ μ - p l₃ μ := fun μ => by linarith [h μ]
  have n4 := p_null l₄
  have n1 := p_null l₁
  have n2 := p_null l₂
  have n3 := p_null l₃
  simp only [mink, e4] at n4 ⊢
  simp only [mink] at n1 n2 n3
  linarith

/-- Statement 5: `s + t + u = 0`. -/
theorem mand_sum (h : Conserved l₁ l₂ l₃ l₄) : mandS l₁ l₂ + mandT l₁ l₃ + mandU l₁ l₄ = 0 := by
  have e4 : ∀ μ, p l₄ μ = p l₁ μ + p l₂ μ - p l₃ μ := fun μ => by linarith [h μ]
  have n4 := p_null l₄
  have n1 := p_null l₁
  have n2 := p_null l₂
  have n3 := p_null l₃
  simp only [mandS, mandT, mandU, mink, e4] at n4 ⊢
  simp only [mink] at n1 n2 n3
  linarith

/-- Statement 5: `s = 4|ε₁₂|²`. -/
theorem mandS_eq : mandS l₁ l₂ = 4 * Complex.normSq (eps l₁ l₂) := by
  unfold mandS; rw [mink_p]; ring

/-- Statement 5: `-t = 4|ε₁₃|²`. -/
theorem neg_mandT_eq : -mandT l₁ l₃ = 4 * Complex.normSq (eps l₁ l₃) := by
  unfold mandT; rw [mink_p]; ring

/-- Statement 5: `-u = 4|ε₁₄|²`. -/
theorem neg_mandU_eq : -mandU l₁ l₄ = 4 * Complex.normSq (eps l₁ l₄) := by
  unfold mandU; rw [mink_p]; ring

/-- Statement 5: `s ≥ 0`. -/
theorem mandS_nonneg : 0 ≤ mandS l₁ l₂ := by
  rw [mandS_eq]; exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)

/-- Statement 5: `t ≤ 0`. -/
theorem mandT_nonpos : mandT l₁ l₃ ≤ 0 := by
  have := neg_mandT_eq (l₁ := l₁) (l₃ := l₃)
  have h0 : 0 ≤ Complex.normSq (eps l₁ l₃) := Complex.normSq_nonneg _
  linarith

/-- Statement 5: `u ≤ 0`. -/
theorem mandU_nonpos : mandU l₁ l₄ ≤ 0 := by
  have := neg_mandU_eq (l₁ := l₁) (l₄ := l₄)
  have h0 : 0 ≤ Complex.normSq (eps l₁ l₄) := Complex.normSq_nonneg _
  linarith

/-- Statement 5: `s = 4|ε₃₄|²`. -/
theorem mandS_eq_34 (h : Conserved l₁ l₂ l₃ l₄) :
    mandS l₁ l₂ = 4 * Complex.normSq (eps l₃ l₄) := by
  unfold mandS; rw [mink_12_eq_34 h, mink_p]; ring

/-- Statement 5: `-t = 4|ε₂₄|²`. -/
theorem neg_mandT_eq_24 (h : Conserved l₁ l₂ l₃ l₄) :
    -mandT l₁ l₃ = 4 * Complex.normSq (eps l₂ l₄) := by
  unfold mandT; rw [mink_13_eq_24 h, mink_p]; ring

/-- Statement 5: `-u = 4|ε₂₃|²`. -/
theorem neg_mandU_eq_23 (h : Conserved l₁ l₂ l₃ l₄) :
    -mandU l₁ l₄ = 4 * Complex.normSq (eps l₂ l₃) := by
  unfold mandU; rw [mink_14_eq_23 h, mink_p]; ring

/-- Statement 5: `|ε₁₂|² = |ε₁₃|² + |ε₁₄|²`; the rates `-t`, `-u` are the pairing weights
of the legs, nonnegative, and `y₁/C = |ε₁₃|²/|ε₁₂|²`, `y₂/C = |ε₁₄|²/|ε₁₂|²`. -/
theorem normSq_eps_sum (h : Conserved l₁ l₂ l₃ l₄) :
    Complex.normSq (eps l₁ l₂) = Complex.normSq (eps l₁ l₃) + Complex.normSq (eps l₁ l₄) := by
  have := mand_sum h
  have a := mandS_eq (l₁ := l₁) (l₂ := l₂)
  have b := neg_mandT_eq (l₁ := l₁) (l₃ := l₃)
  have c := neg_mandU_eq (l₁ := l₁) (l₄ := l₄)
  linarith

end FourLegs

end

end MarkovScattering.MollerSpinors
