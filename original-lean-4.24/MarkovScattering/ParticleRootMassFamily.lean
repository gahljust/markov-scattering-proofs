import MarkovScattering.ParticleRootMassPorts
import Mathlib.Tactic.FieldSimp
import MarkovScattering.ParticleFamilyE8Observer
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Mass readings on the three actual A2 family weights. On a mass flip,
hold the family index or select one of its three root reflections. In a
two-rate subfamily, two off-diagonal readings invert the complete positive
rest spectrum and every ordered mass triple can be realized. -/

open scoped BigOperators

namespace MarkovScattering.ParticleRootMass

open ParticleFamily.E8

noncomputable section

structure FamilyLaw where
  hold : ℝ
  special : ℝ
  common : ℝ
  hold_nonneg : 0 ≤ hold
  special_nonneg : 0 ≤ special
  common_nonneg : 0 ≤ common
  total : hold + special + 2 * common = 1

/-- The distinguished reflection exchanges 0 and 1. Both remaining
transpositions have the common rate. All are actual E8 family moves. -/
def FamilyLaw.jump (L : FamilyLaw) (b : Bool) (u v : Fin 3) : ℝ :=
  (if u = v then L.hold else 0) +
  ∑ z : Fin 3, if a2Action b (fixedGenerator b z) u = v then
    (if z = 2 then L.special else L.common) else 0

def FamilyLaw.matrix (L : FamilyLaw) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![L.hold+L.common,L.special,L.common;
     L.special,L.hold+L.common,L.common;
     L.common,L.common,L.hold+L.special]

private theorem reflection_chart : ∀ (b : Bool) (z u : Fin 3),
    a2Action b (fixedGenerator b z) u =
    ((![![0,2,1],![2,1,0],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) z u) := by decide

theorem FamilyLaw.jump_eq (L : FamilyLaw) (b : Bool) (u v : Fin 3) :
    L.jump b u v = L.matrix u v := by
  fin_cases u <;> fin_cases v <;>
    simp [FamilyLaw.jump, FamilyLaw.matrix, reflection_chart, Fin.sum_univ_succ]

theorem FamilyLaw.matrix_nonneg (L : FamilyLaw) (u v : Fin 3) : 0 ≤ L.matrix u v := by
  have hh := L.hold_nonneg
  have hs := L.special_nonneg
  have hc := L.common_nonneg
  fin_cases u <;> fin_cases v <;> simp [FamilyLaw.matrix] <;> linarith

theorem FamilyLaw.row_total (L : FamilyLaw) (u : Fin 3) : ∑ v, L.matrix u v = 1 := by
  fin_cases u <;> simp [FamilyLaw.matrix, Fin.sum_univ_succ] <;> linarith [L.total]

def wave : Fin 3 → Fin 3 → ℝ := ![![1,-1,0], ![1,1,-2], ![1,1,1]]

def gain (L : FamilyLaw) : Fin 3 → ℝ :=
  ![L.hold+L.common-L.special, L.hold+L.special-L.common, 1]

theorem FamilyLaw.mode (L : FamilyLaw) (b : Bool) (i u : Fin 3) :
    ∑ v, L.jump b u v * wave i v = gain L i * wave i u := by
  simp_rw [FamilyLaw.jump_eq]
  fin_cases i <;> fin_cases u <;> simp [FamilyLaw.matrix, wave, gain, Fin.sum_univ_succ] <;>
    linarith [L.total]

/-- All functions on the family labels have been accounted for. -/
theorem modes_complete (f : Fin 3 → ℝ) (u : Fin 3) :
    f u = (f 0 - f 1)/2 * wave 0 u +
      (f 0 + f 1 - 2*f 2)/6 * wave 1 u +
      (f 0 + f 1 + f 2)/3 * wave 2 u := by
  fin_cases u <;> simp [wave] <;> ring

/-- Determining both lighter rest-gap ratios requires only two off-diagonal
conditional probabilities in the calibrated, nonnegative-gain chamber. -/
theorem mass_readings (L : FamilyLaw) (b : Bool) :
    gain L 0 = 1-2*L.jump b 0 1-L.jump b 0 2 ∧
    gain L 1 = 1-3*L.jump b 0 2 ∧ gain L 2 = 1 := by
  simp [gain, FamilyLaw.jump_eq, FamilyLaw.matrix]
  constructor <;> linarith [L.total]

def fit (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : FamilyLaw where
  hold := (u+v)/2
  common := (1-v)/3
  special := (1-v)/3 + (v-u)/2
  hold_nonneg := by linarith
  common_nonneg := by linarith
  special_nonneg := by linarith
  total := by ring

theorem fitted_gains (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    gain (fit u v hu huv hv) = ![u,v,1] := by
  funext i
  fin_cases i <;> simp [fit, gain] <;> ring

/-- A single positive largest gap (the event rate) sets the unit; the
ordered lighter gaps are arbitrary including coincidence and zero. -/
theorem realizes_three (m₀ m₁ m₂ : ℝ) (h₀ : 0 ≤ m₀) (h₁ : m₀ ≤ m₁)
    (h₂ : m₁ ≤ m₂) (hpos : 0 < m₂) :
    ∃ L : FamilyLaw, ∀ i : Fin 3, m₂ * gain L i = (![m₀,m₁,m₂] : Fin 3 → ℝ) i := by
  have hu : 0 ≤ m₀/m₂ := div_nonneg h₀ hpos.le
  have huv := div_le_div_of_nonneg_right h₁ hpos.le
  have hv : m₁/m₂ ≤ 1 := (div_le_one hpos).2 h₂
  refine ⟨fit _ _ hu huv hv, fun i => ?_⟩
  rw [fitted_gains]
  fin_cases i <;> simp <;> field_simp [hpos.ne']

/-- Multiplication by any family-independent probe has zero matrix elements
between different modes, regardless of the two chosen family rates. -/
theorem family_blind_selection (i j : Fin 3) (h : i ≠ j) (a : ℝ) :
    ∑ u, wave i u * (a * wave j u) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [wave, Fin.sum_univ_succ] <;> ring

/-- Direct action of the complete mass-flip endpoint experiment. -/
def flipRead (L : FamilyLaw) (f : RootPair → ℝ) (r : RootPair) : ℝ :=
  ∑ v, L.jump r.1 (rootFamily r) v * f (rootFlip r v)

theorem same_root_mass_gate (L : FamilyLaw) (f : Bool → ParticleD5.Spinor → ℝ)
    (i : Fin 3) (r : RootPair) :
    flipRead L (fun z => f z.1 (rootBits z) * wave i (rootFamily z)) r =
    f (!r.1) (partner (rootBits r)) * (gain L i * wave i (rootFamily r)) := by
  unfold flipRead
  simp only [rootFlip, rootBits_at, rootFamily_at]
  change (∑ v, L.jump r.1 (rootFamily r) v * (f (!r.1) (partner (rootBits r)) * wave i v)) = _
  rw [← L.mode r.1 i (rootFamily r), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

end
end MarkovScattering.ParticleRootMass
