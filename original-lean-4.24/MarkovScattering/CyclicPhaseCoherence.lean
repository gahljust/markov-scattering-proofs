import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace MarkovScattering.CyclicPhaseCoherence

variable {J : Type*} [Fintype J]

/-- The first character of the phase row when each phase is represented by its
unit complex value. -/
noncomputable def mean (p : J → ℝ) (z : J → ℂ) : ℂ :=
  ∑ j, (p j : ℂ) * z j

/-- The squared distances from the mean have the same weighted average as the
squared phasor magnitudes, less the squared magnitude of the mean itself. -/
theorem variance (p : J → ℝ) (z : J → ℂ) (hp : ∑ j, p j = 1)
    (hz : ∀ j, Complex.normSq (z j) = 1) :
    (∑ j, p j * Complex.normSq (z j - mean p z)) =
      1 - Complex.normSq (mean p z) := by
  let m := mean p z
  change (∑ j, p j * Complex.normSq (z j - m)) = 1 - Complex.normSq m
  have hcross : (∑ j, p j * (z j * conj m).re) = Complex.normSq m := by
    calc
      (∑ j, p j * (z j * conj m).re) =
          (∑ j, ((p j : ℂ) * z j) * conj m).re := by
        rw [← Complex.coe_reAddGroupHom, map_sum]
        simp only [Complex.coe_reAddGroupHom, mul_assoc, Complex.re_ofReal_mul]
      _ = Complex.normSq m := by
        rw [← Finset.sum_mul]
        change (m * conj m).re = _
        rw [Complex.mul_conj, Complex.ofReal_re]
  calc
    (∑ j, p j * Complex.normSq (z j - m)) =
        (∑ j, p j * (1 + Complex.normSq m)) -
          2 * ∑ j, p j * (z j * conj m).re := by
      simp only [Complex.normSq_sub, hz, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 1 - Complex.normSq m := by rw [← Finset.sum_mul, hp, hcross]; ring

/-- A row that preserves unit magnitude puts all its positive weight on
phasors equal to its mean. -/
theorem phase_eq_mean_of_pos (p : J → ℝ) (z : J → ℂ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1)
    (hz : ∀ j, ‖z j‖ = 1) (hm : ‖mean p z‖ = 1)
    {j : J} (hj : 0 < p j) : z j = mean p z := by
  have hzSq (i : J) : Complex.normSq (z i) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz i, one_pow]
  have hsum : (∑ i, p i * Complex.normSq (z i - mean p z)) = 0 := by
    rw [variance p z hp hzSq, Complex.normSq_eq_norm_sq, hm]
    simp
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp₀ i) (Complex.normSq_nonneg _))).mp hsum j (Finset.mem_univ j)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hj.ne'))

/-- The coherent rows are exactly the simplex faces supported in one fiber of
the phasor map. -/
theorem unit_mean_iff_supported_in_phase (p : J → ℝ) (z : J → ℂ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) (hz : ∀ j, ‖z j‖ = 1) :
    ‖mean p z‖ = 1 ↔ ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ j, 0 < p j → z j = w := by
  constructor
  · intro hm
    exact ⟨mean p z, hm, fun j hj => phase_eq_mean_of_pos p z hp₀ hp hz hm hj⟩
  · rintro ⟨w, hw, hs⟩
    have he : mean p z = w := calc
      mean p z = ∑ j, (p j : ℂ) * w := by
        apply Finset.sum_congr rfl
        intro j _
        rcases (hp₀ j).eq_or_lt with h | h
        · simp [← h]
        · rw [hs j h]
      _ = w := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, hp, Complex.ofReal_one, one_mul]
    rw [he, hw]

/-- If the cyclic character separates the phase labels, a coherent probability
row is a point mass. -/
theorem point_mass_of_unit_mean [DecidableEq J] (p : J → ℝ) (z : J → ℂ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1)
    (hz : ∀ j, ‖z j‖ = 1) (hi : Function.Injective z) (hm : ‖mean p z‖ = 1) :
    ∃ j, ∀ i, p i = if i = j then 1 else 0 := by
  have hex : ∃ j, 0 < p j := by
    by_contra h
    have hzero : ∀ k, p k = 0 := fun k =>
      le_antisymm (le_of_not_gt (fun hk => h ⟨k, hk⟩)) (hp₀ k)
    simp [hzero] at hp
  obtain ⟨j, hj⟩ := hex
  have hother (i : J) (hij : i ≠ j) : p i = 0 := by
    apply le_antisymm _ (hp₀ i)
    apply le_of_not_gt
    intro h
    exact hij (hi ((phase_eq_mean_of_pos p z hp₀ hp hz hm h).trans
      (phase_eq_mean_of_pos p z hp₀ hp hz hm hj).symm))
  have hjone : p j = 1 := by
    rw [Finset.sum_eq_single j (fun i _ h => hother i h) (by simp)] at hp
    exact hp
  exact ⟨j, fun i => by by_cases h : i = j <;> simp_all⟩

end MarkovScattering.CyclicPhaseCoherence
