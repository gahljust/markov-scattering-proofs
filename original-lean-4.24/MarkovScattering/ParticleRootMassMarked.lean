import MarkovScattering.ParticleRootMassFamily
import MarkovScattering.FourPhase
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Marked family flips with an identical unmarked endpoint law for all
mass matrices. Three A2 reflections cost 1/3 per family destination. The
four possible recorded turns encode the local complex readout. In its
singular-vector frames the mass response is diagonal and the change of
left frames gives the charged current of a family-preserving weak move. -/

namespace MarkovScattering.ParticleRootMass

open scoped BigOperators Matrix ComplexConjugate
open ParticleFamily.E8

noncomputable section

abbrev Mix := Matrix (Fin 3) (Fin 3) ℂ

def cost (z : ℂ) : ℝ := ∑ r, FourPhase.weight z r

/-- Rates measured per endpoint pair. The same budget is used in every model. -/
def turnRate (budget : ℝ) (z : ℂ) (r : Fin 4) : ℝ :=
  FourPhase.weight z r + (budget - cost z)/4

theorem turnRate_nonneg {B : ℝ} {z : ℂ} (h : cost z ≤ B) (r : Fin 4) :
    0 ≤ turnRate B z r := by
  unfold turnRate
  linarith [FourPhase.weight_nonneg z r]

theorem unmarked_turnRate (B : ℝ) (z : ℂ) : ∑ r, turnRate B z r = B := by
  simp [turnRate, Finset.sum_add_distrib, cost]
  ring

theorem marked_turnRate (B : ℝ) (z : ℂ) :
    ∑ r, (turnRate B z r : ℂ) * FourPhase.phase r = z := by
  simp only [turnRate, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
    FourPhase.decompose, ← Finset.mul_sum, FourPhase.sum_phase, mul_zero, add_zero]

/-- Necessary as well as sufficient: a complex entry fits inside a fixed
unmarked rate B exactly when its quarter-phase cost fits. -/
theorem cost_eq (z : ℂ) : cost z = |z.re| + |z.im| := by
  simp [cost, FourPhase.weight, Fin.sum_univ_four]
  have part (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
    rcases le_total 0 a with h|h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
  linarith [part z.re, part z.im]

theorem realizable_iff (B : ℝ) (z : ℂ) :
    (∃ w : Fin 4 → ℝ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = B ∧
      ∑ r, (w r : ℂ) * FourPhase.phase r = z) ↔ cost z ≤ B := by
  constructor
  · rintro ⟨w,hn,rfl,h⟩
    subst z
    rw [cost_eq]
    simp [FourPhase.phase, Fin.sum_univ_four]
    have h₁ := abs_sub_le (w 0) 0 (w 2)
    have h₂ := abs_sub_le (w 1) 0 (w 3)
    simp [abs_of_nonneg (hn _)] at h₁ h₂
    simp only [← sub_eq_add_neg] at *
    linarith
  · intro h
    exact ⟨turnRate B z,turnRate_nonneg h,unmarked_turnRate .., marked_turnRate ..⟩

/-- Any finite collection of complex mass blocks fits one finite positive
clock. Accumulating the costs avoids an unobservable change of clock from
one edge or conjugate sector to another. -/
theorem common_budget {C : Type*} [Fintype C] (M : C → Mix) :
    ∃ B : ℝ, 0 < B ∧ ∀ c i j, cost (M c i j) ≤ B := by
  let e (t : C × Fin 3 × Fin 3) := cost (M t.1 t.2.1 t.2.2)
  have he (t) : 0 ≤ e t := Finset.sum_nonneg fun r _ => FourPhase.weight_nonneg _ r
  refine ⟨1 + ∑ t, e t, by linarith [Finset.sum_nonneg (s := Finset.univ) (fun t _ => he t)], ?_⟩
  intro c i j
  have h := Finset.single_le_sum (f := e) (fun t _ => he t) (Finset.mem_univ (c,i,j))
  change e (c,i,j) ≤ _
  linarith

/-- Rates sum to 3B per row; after dividing by the common clock each
unmarked destination has probability 1/3. Conjugate transpose on the other
chiral endpoint preserves the same bound. -/
def massRates (B : ℝ) (M : Mix) (i j : Fin 3) := turnRate B (M i j)

theorem family_rate_total (B : ℝ) (M : Mix) (i : Fin 3) :
    ∑ j, ∑ r, massRates B M i j r = 3 * B := by
  simp [massRates, unmarked_turnRate]

theorem mass_from_rates (B : ℝ) (M : Mix) (i j : Fin 3) :
    ∑ r, (massRates B M i j r : ℂ) * FourPhase.phase r = M i j := marked_turnRate ..

theorem conjugate_budget (B : ℝ) (M : Mix) (h : ∀ i j, cost (M i j) ≤ B) :
    ∀ i j, cost (Mᴴ i j) ≤ B := by
  intro i j
  simpa [cost_eq, Matrix.conjTranspose_apply] using h j i

/-- A common weak detector preserves the family coordinate in the original
basis. Mixing is the overlap of the two measured left mass frames. -/
def chargedCurrent (left₁ left₂ : Mix) : Mix := left₁ᴴ * left₂

def massBlock (left right : Mix) (m : Fin 3 → ℝ) : Mix :=
  left * Matrix.diagonal (fun i => (m i : ℂ)) * rightᴴ

theorem diagonal_mass_readout (left right : Mix) (m : Fin 3 → ℝ)
    (hl : leftᴴ * left = 1) (hr : rightᴴ * right = 1) :
    leftᴴ * massBlock left right m * right = Matrix.diagonal (fun i => (m i : ℂ)) := by
  simp only [massBlock, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  rw [Matrix.mul_assoc, hr, Matrix.mul_one]

/-- One mass block for each of two partners. Their spectra and any chosen
unitary current can coexist on the same unsigned reflection destinations.
All nontrivial flavor information is carried by the measured turns. -/
theorem prescribed_pair (V : Mix) (hV : Vᴴ * V = 1) (m n : Fin 3 → ℝ) :
    let A := massBlock 1 1 m
    let D := massBlock V 1 n
    ((1 : Mix)ᴴ * A * 1 = Matrix.diagonal (fun i => (m i : ℂ))) ∧
    (Vᴴ * D * 1 = Matrix.diagonal (fun i => (n i : ℂ))) ∧
    chargedCurrent 1 V = V ∧
    ∃ B : ℝ, 0 < B ∧ ∀ (b : Bool) i j, cost ((if b then A else D) i j) ≤ B := by
  dsimp only
  refine ⟨diagonal_mass_readout 1 1 m (by simp) (by simp),
    diagonal_mass_readout V 1 n hV (by simp), by simp [chargedCurrent], ?_⟩
  exact common_budget (fun b : Bool => if b then massBlock 1 1 m else massBlock V 1 n)

end
end MarkovScattering.ParticleRootMass
