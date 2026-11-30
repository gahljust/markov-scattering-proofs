import MarkovScattering.ParticleDiracLine
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Ring.GeomSum

/-! A source coefficient with a finite labelled photon set is a coefficient
from a single sourced inverse. The subset register implements square-free
source variables. An insertion of a batch can also represent a contact. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev SourceRegister (J : Type*) := Fin 4 × Finset J
abbrev SourceMatrix (J : Type*) := Matrix (SourceRegister J) (SourceRegister J) ℂ

/-- Strictly triangular source. The batch T\S is consumed at its own
vertex, and occupied labels cannot be inserted a second time. -/
def strictSource (W : Finset J → Finset J → SpinMatrix) : SourceMatrix J :=
  fun t s => if s.2 ⊂ t.2 then W t.2 s.2 t.1 s.1 else 0

def sourcedKinetic (D : Finset J → SpinMatrix) (W : Finset J → Finset J → SpinMatrix) :
    SourceMatrix J :=
  Matrix.blockDiagonal D - strictSource W

def weightedSource (G : Finset J → SpinMatrix) (W : Finset J → Finset J → SpinMatrix) :
    SourceMatrix J :=
  Matrix.blockDiagonal G * strictSource W

theorem weightedSource_entry (G : Finset J → SpinMatrix) (W : Finset J → Finset J → SpinMatrix)
    (t s : SourceRegister J) :
    weightedSource G W t s = if s.2 ⊂ t.2 then (G t.2 * W t.2 s.2) t.1 s.1 else 0 := by
  rcases t with ⟨i,T⟩
  rcases s with ⟨j,S⟩
  simp only [weightedSource,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply,strictSource,ite_mul,zero_mul]
  simp_rw [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h : S ⊂ T <;> simp [h]

private theorem rank_power_zero {A : Type*} [Fintype A] [DecidableEq A]
    (rank : A → ℕ) (N : Matrix A A ℂ)
    (causal : ∀ t s, rank t ≤ rank s → N t s = 0)
    (k : ℕ) (t s : A) (h : rank t < rank s+k) : (N^k) t s = 0 := by
  induction k generalizing t s with
  | zero =>
    have he : t ≠ s := by rintro rfl; omega
    simp [he]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro v _
    by_cases he : rank t ≤ rank v
    · rw [causal _ _ he,zero_mul]
    · rw [ih _ _ (by omega),mul_zero]

theorem weightedSource_nilpotent (G : Finset J → SpinMatrix) (W : Finset J → Finset J → SpinMatrix) :
    (weightedSource G W)^(Fintype.card J+1) = 0 := by
  ext t s
  have hc (u v : SourceRegister J) (h : u.2.card ≤ v.2.card) :
      weightedSource G W u v = 0 := by
    rw [weightedSource_entry,if_neg]
    exact fun h' => (Nat.not_lt_of_ge h) (Finset.card_lt_card h')
  have hb : t.2.card ≤ Fintype.card J := Finset.card_le_univ _
  exact rank_power_zero (fun u => u.2.card) _ hc _ _ _ (by
    change t.2.card < s.2.card + (Fintype.card J+1)
    omega)

/-- Finite transfer polynomial in the square-free source. -/
def finiteResponse (G : Finset J → SpinMatrix) (W : Finset J → Finset J → SpinMatrix) :
    SourceMatrix J :=
  (∑ k ∈ Finset.range (Fintype.card J+1), (weightedSource G W)^k) * Matrix.blockDiagonal G

theorem sourcedKinetic_mul_response (D G : Finset J → SpinMatrix) (W : Finset J → Finset J → SpinMatrix)
    (hDG : ∀ S, D S * G S = 1) :
    sourcedKinetic D W * finiteResponse G W = 1 := by
  let N := weightedSource G W
  let R := ∑ k ∈ Finset.range (Fintype.card J+1), N^k
  have hD : Matrix.blockDiagonal D * Matrix.blockDiagonal G = 1 := by
    rw [← Matrix.blockDiagonal_mul]
    change Matrix.blockDiagonal (D*G) = 1
    have h : D*G = 1 := funext hDG
    rw [h,Matrix.blockDiagonal_one]
  have hQ : sourcedKinetic D W = Matrix.blockDiagonal D * (1-N) := by
    rw [sourcedKinetic,Matrix.mul_sub,mul_one]
    unfold N weightedSource
    rw [← mul_assoc,hD,one_mul]
  change sourcedKinetic D W * (R * Matrix.blockDiagonal G) = 1
  rw [hQ,mul_assoc,← mul_assoc (1-N) R (Matrix.blockDiagonal G),mul_neg_geom_sum,
    weightedSource_nilpotent,sub_zero,one_mul,hD]

/-- The exact square-free inverse, with any finite contact coefficients
included in the same source matrix. -/
theorem sourcedKinetic_inv (D G : Finset J → SpinMatrix) (W : Finset J → Finset J → SpinMatrix)
    (hDG : ∀ S, D S * G S = 1) :
    (sourcedKinetic D W)⁻¹ = finiteResponse G W :=
  Matrix.inv_eq_right_inv (sourcedKinetic_mul_response D G W hDG)

theorem sourcedKinetic_inv_mul (D G : Finset J → SpinMatrix) (W : Finset J → Finset J → SpinMatrix)
    (hDG : ∀ S, D S * G S = 1) :
    (sourcedKinetic D W)⁻¹ * sourcedKinetic D W = 1 := by
  rw [sourcedKinetic_inv D G W hDG]
  exact Matrix.mul_eq_one_comm.mp (sourcedKinetic_mul_response D G W hDG)

end
end MarkovScattering.ParticleDiracLine
