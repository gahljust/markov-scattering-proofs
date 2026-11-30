import MarkovScattering.GraphMomentum
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! The Fourier data of the finite regulated momentum sum factor edge by edge.
Finite character orthogonality reconstructs every momentum sector, including
those in which the local complex weights interfere destructively. -/

namespace MarkovScattering.GraphMomentum
noncomputable section
variable {H B : Type*} [Fintype H] [Fintype B] [AddCommGroup B] [DecidableEq B] {n : ℕ}

private theorem char_sum {J G : Type*} [AddCommGroup G] (χ : AddChar G ℂ) (S : Finset J) (g : J → G) :
    χ (∑ i ∈ S, g i) = ∏ i ∈ S, χ (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

/-- All the local transforms use the same character of the cumulative balance group. -/
def spectrum (d : Fin n → H → B) (w : Fin n → H → ℂ) (χ : AddChar B ℂ) : ℂ :=
  ∏ i, ∑ q, w i q * χ (d i q)

theorem fourier_flowSum (d : Fin n → H → B) (w : Fin n → H → ℂ) (χ : AddChar B ℂ) :
    (∑ x, flowSum d w x * χ x) = spectrum d w χ := by
  unfold flowSum spectrum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp [ite_mul,Finset.prod_mul_distrib,char_sum]

/-- Exact finite inverse Fourier transform with its normalization, for all
external momenta. It requires the local weights only. -/
theorem inverse_spectrum (d : Fin n → H → B) (w : Fin n → H → ℂ) (x : B) :
    (∑ χ : AddChar B ℂ, spectrum d w χ * χ (-x)) =
      (Fintype.card B : ℂ) * readout d w x := by
  classical
  rw [readout_eq_flowSum]
  simp_rw [← fourier_flowSum,Finset.sum_mul,mul_assoc,← AddChar.map_add_eq_mul,← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
  simp [mul_comm]

/-- Two experiments (even with different numbers of edges and different
momentum alphabets) agree in every external sector exactly when all products
of local Fourier responses agree. -/
theorem agree_iff_spectra {J : Type*} [Fintype J] {m : ℕ}
    (d : Fin n → H → B) (w : Fin n → H → ℂ) (e : Fin m → J → B) (v : Fin m → J → ℂ) :
    (∀ x, readout d w x = readout e v x) ↔ ∀ χ, spectrum d w χ = spectrum e v χ := by
  constructor
  · intro h χ
    simp_rw [← fourier_flowSum,← readout_eq_flowSum,h]
  · intro h x
    have hc : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply mul_left_cancel₀ hc
    simp_rw [← inverse_spectrum,h]

section Graph
variable {V K : Type*} [Fintype V] [DecidableEq V] [AddCommGroup K]

/-- A character chosen at each vertex defines a character of all external balances. -/
def vertexWave (ψ : V → AddChar K ℂ) : AddChar (V → K) ℂ where
  toFun x := ∏ v, ψ v (x v)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem vertexWave_edge (ψ : V → AddChar K ℂ) (s t : V) (q : K) :
    vertexWave ψ (incidence s t q) = ψ t q / ψ s q := by
  change (∏ v, ψ v (incidence s t q v)) = _
  simp only [incidence,AddChar.map_sub_eq_div,Finset.prod_div_distrib]
  have h (v₀ : V) : (∏ v, ψ v (if v₀=v then q else 0)) = ψ v₀ q := by
    classical
    simp [apply_ite]
  rw [h,h]

/-- Every character of all balances decomposes into its restrictions to
one vertex at a time, so local characters suffice for the inverse. -/
theorem exists_vertexWave (χ : AddChar (V → K) ℂ) : ∃ ψ, vertexWave ψ = χ := by
  let ψ (v : V) : AddChar K ℂ :=
    { toFun := fun q => χ (Pi.single v q)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp [Pi.single_add, AddChar.map_add_eq_mul] }
  refine ⟨ψ,?_⟩
  ext x
  change (∏ v, χ (Pi.single v (x v))) = χ x
  rw [← char_sum]
  congr 1
  ext v
  simp [Finset.sum_apply, Finset.sum_pi_single]

theorem edge_factorization [Fintype K] [DecidableEq K]
    (s t : Fin n → V) (w : Fin n → K → ℂ) (ψ : V → AddChar K ℂ) :
    (∑ x, readout (fun i => incidence (s i) (t i)) w x * vertexWave ψ x) =
      ∏ i, ∑ q, w i q * (ψ (t i) q / ψ (s i) q) := by
  simp_rw [readout_eq_flowSum]
  rw [fourier_flowSum]
  simp only [spectrum, vertexWave_edge]

end Graph
end
end MarkovScattering.GraphMomentum
