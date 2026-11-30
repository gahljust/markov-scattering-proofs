import MarkovScattering.ParticleBosonD5
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The five adjoint zero-weight occurrences are distinct from the 40 root
states. The chosen Cartan directions are two colour coroots, twice weak
isospin, six times hypercharge and the common port direction (X).
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5.Boson

/-- The ordered Cartan directions are (C,D,2T_3,6Y,X). -/
def cartanDirection : Fin 5 → Fin 5 → ℤ :=
  ![![1, -1, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 0, 0, 1, -1],
    ![2, 2, 2, -3, -3], ![1, 1, 1, 1, 1]]

def cartanPairing (i : Fin 5) (v : Fin 5 → ℝ) : ℝ :=
  ∑ j, (cartanDirection i j : ℝ) * v j

private theorem fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  decide

private theorem cartanPairing_formulas (v : Fin 5 → ℝ) :
    cartanPairing 0 v = v 0 - v 1 ∧
    cartanPairing 1 v = v 1 - v 2 ∧
    cartanPairing 2 v = v 3 - v 4 ∧
    cartanPairing 3 v = 2 * (v 0 + v 1 + v 2) - 3 * (v 3 + v 4) := by
  simp only [cartanPairing, Fin.sum_univ_five]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((1 : ℤ) : ℝ) * v 0 + ((-1 : ℤ) : ℝ) * v 1 +
      ((0 : ℤ) : ℝ) * v 2 + ((0 : ℤ) : ℝ) * v 3 + ((0 : ℤ) : ℝ) * v 4 = _
    push_cast
    ring
  · change ((0 : ℤ) : ℝ) * v 0 + ((1 : ℤ) : ℝ) * v 1 +
      ((-1 : ℤ) : ℝ) * v 2 + ((0 : ℤ) : ℝ) * v 3 + ((0 : ℤ) : ℝ) * v 4 = _
    push_cast
    ring
  · change ((0 : ℤ) : ℝ) * v 0 + ((0 : ℤ) : ℝ) * v 1 +
      ((0 : ℤ) : ℝ) * v 2 + ((1 : ℤ) : ℝ) * v 3 + ((-1 : ℤ) : ℝ) * v 4 = _
    push_cast
    ring
  · change ((2 : ℤ) : ℝ) * v 0 + ((2 : ℤ) : ℝ) * v 1 +
      ((2 : ℤ) : ℝ) * v 2 + ((-3 : ℤ) : ℝ) * v 3 + ((-3 : ℤ) : ℝ) * v 4 = _
    push_cast
    ring

/-- The common direction (X) is the entire orthogonal complement of the
four Standard-Model Cartan directions in this five-dimensional space. -/
theorem standard_cartan_complement (v : Fin 5 → ℝ) :
    (∀ i : Fin 5, i ≠ 4 → cartanPairing i v = 0) ↔ ∃ a : ℝ, ∀ i, v i = a := by
  obtain ⟨p0, p1, p2, p3⟩ := cartanPairing_formulas v
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    rw [p0] at h0
    rw [p1] at h1
    rw [p2] at h2
    rw [p3] at h3
    refine ⟨v 0, fun i => ?_⟩
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · rfl
    · linarith
    · linarith
    · linarith
    · linarith
  · rintro ⟨a, ha⟩ i hi
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simp only [p0, ha, sub_self]
    · simp only [p1, ha, sub_self]
    · simp only [p2, ha, sub_self]
    · simp only [p3, ha]
      ring
    · exact False.elim (hi rfl)

def cartanObservableInt (i : Fin 5) (x : RootWeight) : ℤ :=
  ∑ j, cartanDirection i j * (x.1 j).val

noncomputable def cartanObservable (i : Fin 5) (x : RootWeight) : ℝ :=
  cartanObservableInt i x

def cartanEigenvalueNumerator (i : Fin 5) : ℕ := ![1, 1, 2, 4, 4] i

private theorem cartan_observable_step : ∀ (i : Fin 5) (x : RootWeight),
    (∑ j, cartanObservableInt i (reflect j x)) =
      (cartanEigenvalueNumerator i : ℤ) * cartanObservableInt i x := by
  decide

noncomputable def uniformRootWalk : ParticleWalk.Walk RootWeight (Fin 4) :=
  walk 2 (fun _ => 1) (fun _ => zero_lt_one)

/-- For the uniform restricted root walk, the noncentral Cartan directions
relax with eigenvalues (1/4,1/4,1/2), and (Y,X) are conserved. -/
theorem cartan_observable_eigenvalue (i : Fin 5) (x : RootWeight) :
    ∑ y, uniformRootWalk.kernel x y * cartanObservable i y =
      (cartanEigenvalueNumerator i : ℝ) / 4 * cartanObservable i x := by
  rw [uniformRootWalk.kernel_apply_eq_reflection_sum]
  change (∑ j : Fin 4, 1 * cartanObservable i (reflect j x)) / (∑ _ : Fin 4, (1 : ℝ)) = _
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, cartanObservable, ← Int.cast_sum, cartan_observable_step,
    Int.cast_mul, Int.cast_natCast]
  ring

theorem central_observables_preserved : ∀ (i : Fin 4) (x : RootWeight),
    cartanObservableInt 3 (reflect i x) = cartanObservableInt 3 x ∧
    cartanObservableInt 4 (reflect i x) = cartanObservableInt 4 x := by
  decide

/-- Weight occurrences in the adjoint table, with tags for the multiplicity
of the zero weight. Only the left summand is a state of the root walk. -/
abbrev AdjointOccurrence := RootWeight ⊕ Fin 5

def adjointWeight : AdjointOccurrence → Cartesian
  | .inl x => x.1
  | .inr _ => fun _ => .zero

def gaugeCounterpart : AdjointOccurrence → Bool
  | .inl x => (rootSector x).hasGaugeCounterpart
  | .inr i => i ≠ 4

theorem adjoint_card : Fintype.card AdjointOccurrence = 45 := by
  decide

theorem zero_multiplicity :
    (Finset.univ.filter fun a : AdjointOccurrence => adjointWeight a = (fun _ => .zero)).card = 5 ∧
    ¬ ∃ x : RootWeight, x.1 = (fun _ => .zero) := by
  decide

/-- There are 8 Standard-Model-type root states and 4 Standard-Model Cartan
directions. The complement is 32 root states and the Cartan direction (X). -/
theorem adjoint_counterpart_split :
    (Finset.univ.filter fun a : AdjointOccurrence => gaugeCounterpart a = true).card = 12 ∧
    (Finset.univ.filter fun a : AdjointOccurrence => gaugeCounterpart a = false).card = 33 := by
  decide

/-- The (SU(5)) grade (chi) is zero on the Cartan and on difference roots. -/
def chi : AdjointOccurrence → ℤ
  | .inl x => -2 * (colourSum x.1 + weakSum x.1)
  | .inr _ => 0

inductive SU5Sector
  | adjoint | cartanSinglet | ten | antiTen
  deriving DecidableEq

def su5Sector : AdjointOccurrence → SU5Sector
  | .inr i => if i = 4 then .cartanSinglet else .adjoint
  | .inl x =>
    match rootSector x with
    | .gluon | .weakCharged | .su5X | .su5XConjugate => .adjoint
    | .flippedX | .quarkLeptonConjugate | .chargedSingletConjugate => .ten
    | _ => .antiTen

def SU5Sector.size : SU5Sector → ℕ
  | .adjoint => 24
  | .cartanSinglet => 1
  | .ten | .antiTen => 10

def SU5Sector.grade : SU5Sector → ℤ
  | .adjoint | .cartanSinglet => 0
  | .ten => 4
  | .antiTen => -4

theorem su5_sector_chi : ∀ a : AdjointOccurrence, chi a = (su5Sector a).grade := by
  decide

theorem su5_sector_size (s : SU5Sector) :
    (Finset.univ.filter fun a => su5Sector a = s).card = s.size := by
  cases s <;> decide

end MarkovScattering.ParticleD5.Boson
