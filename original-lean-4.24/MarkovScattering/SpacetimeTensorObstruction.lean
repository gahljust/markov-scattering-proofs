import MarkovScattering.SpacetimeCycleTrace

/-!
# Independent cycle directions do not give the Lorentz speed law

The product of two biased Markov cycles is stochastic and its two observed
drifts are the marginal drifts of the original chains. Its unnormalized
constant-mode energy is multiplicative. For these actual energy and drift
data, the speed exceeds the speed inferred from a Lorentz shell by the
product of the two squared marginal drifts.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators

def tensorCycleKernel (n m : ℕ) (η θ : ℝ) (x y : ZMod n × ZMod m) : ℝ :=
  cycleKernel n η x.1 y.1 * cycleKernel m θ x.2 y.2

theorem tensorCycleKernel_stochastic (n m : ℕ) [NeZero n] [NeZero m] (η θ : ℝ) :
    (∀ x y, 0 ≤ tensorCycleKernel n m η θ x y) ∧
      ∀ x, ∑ y : ZMod n × ZMod m, tensorCycleKernel n m η θ x y = 1 := by
  obtain ⟨hn, hrn, _⟩ := cycleKernel_doublyStochastic n η
  obtain ⟨hm, hrm, _⟩ := cycleKernel_doublyStochastic m θ
  refine ⟨fun x y => mul_nonneg (hn x.1 y.1) (hm x.2 y.2), ?_⟩
  intro x
  rw [Fintype.sum_prod_type]
  simp only [tensorCycleKernel, ← Finset.mul_sum, hrm, mul_one, hrn]

/-- Signed displacement on the two distinct edges of a cycle. -/
def cycleSignedStep (n : ℕ) (x y : ZMod n) : ℝ :=
  if y = x + 1 then 1 else if y = x - 1 then -1 else 0

theorem cycleSignedStep_expectation (n : ℕ) [NeZero n] (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    ∑ y, cycleKernel n η x y * cycleSignedStep n x y = cycleDrift n η x := by
  obtain ⟨hp, hm⟩ := cycleKernel_neighbors n hn η x
  rw [cycleKernel_apply, cycleDrift, hp, hm]
  simp only [cycleSignedStep, (cycleNeighbors_ne n hn x).symm, if_false, if_true, mul_one,
    mul_neg, ← sub_eq_add_neg, cycleForward, cycleBackward]

/-- Actual observer displacement expectations under the product kernel. -/
def tensorCycleDrift (n m : ℕ) [NeZero n] [NeZero m] (η θ : ℝ) (x : ZMod n × ZMod m) :
    ℝ × ℝ :=
  (∑ y : ZMod n × ZMod m, tensorCycleKernel n m η θ x y * cycleSignedStep n x.1 y.1,
   ∑ y : ZMod n × ZMod m, tensorCycleKernel n m η θ x y * cycleSignedStep m x.2 y.2)

theorem tensorCycleDrift_eq (n m : ℕ) [NeZero n] [NeZero m] (hn : 3 ≤ n) (hm : 3 ≤ m)
    (η θ : ℝ) (x : ZMod n × ZMod m) :
    tensorCycleDrift n m η θ x = (cycleDrift n η x.1, cycleDrift m θ x.2) := by
  have hnr := (cycleKernel_doublyStochastic n η).2.1
  have hmr := (cycleKernel_doublyStochastic m θ).2.1
  apply Prod.ext
  · change (∑ y : ZMod n × ZMod m,
      tensorCycleKernel n m η θ x y * cycleSignedStep n x.1 y.1) = _
    rw [Fintype.sum_prod_type]
    simp only [tensorCycleKernel]
    calc
      _ = ∑ a : ZMod n, (cycleKernel n η x.1 a * cycleSignedStep n x.1 a) *
          (∑ b : ZMod m, cycleKernel m θ x.2 b) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = _ := by simp only [hmr, mul_one, cycleSignedStep_expectation n hn]
  · change (∑ y : ZMod n × ZMod m,
      tensorCycleKernel n m η θ x y * cycleSignedStep m x.2 y.2) = _
    rw [Fintype.sum_prod_type_right]
    simp only [tensorCycleKernel]
    calc
      _ = ∑ b : ZMod m, (∑ a : ZMod n, cycleKernel n η x.1 a) *
          (cycleKernel m θ x.2 b * cycleSignedStep m x.2 b) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ = _ := by simp only [hnr, one_mul, cycleSignedStep_expectation m hm]

/-- The unnormalized tensor transfer matrix has a multiplicative constant-mode energy. -/
theorem tensorCycle_constant_mode (n m : ℕ) [NeZero n] [NeZero m]
    (η θ a : ℝ) (x : ZMod n × ZMod m) :
    ∑ y : ZMod n × ZMod m, (cycleWeight n η x.1 y.1 * cycleWeight m θ x.2 y.2) * a =
      (cycleEnergy η * cycleEnergy θ) * a := by
  rw [← Finset.sum_mul, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, cycleWeight_row_sum]
  rw [← Finset.sum_mul, cycleWeight_row_sum]

private theorem cycleSpeed_deficit (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    1 - cycleDrift n η x ^ 2 = (2 / cycleEnergy η) ^ 2 := by
  have h := (cycleShell_minkowski n hn η x).2
  change cycleEnergy η ^ 2 - (cycleEnergy η * cycleDrift n η x) ^ 2 = 4 at h
  field_simp [(cycleEnergy_pos η).ne']
  nlinarith only [h]

/-- Independent observed directions have a strictly positive Lorentz-speed
defect when both drifts are nonzero. -/
theorem tensorCycle_lorentz_speed_defect (n m : ℕ) [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m) (η θ : ℝ) (x : ZMod n × ZMod m) :
    let v := tensorCycleDrift n m η θ x
    let E := cycleEnergy η * cycleEnergy θ
    v.1 ^ 2 + v.2 ^ 2 - (1 - (4 / E) ^ 2) = v.1 ^ 2 * v.2 ^ 2 := by
  dsimp only
  rw [tensorCycleDrift_eq n m hn hm]
  have hη := cycleSpeed_deficit n hn η x.1
  have hθ := cycleSpeed_deficit m hm θ x.2
  have hE : 4 / (cycleEnergy η * cycleEnergy θ) =
      (2 / cycleEnergy η) * (2 / cycleEnergy θ) := by
    field_simp [(cycleEnergy_pos η).ne', (cycleEnergy_pos θ).ne']
    ring
  rw [hE, mul_pow, ← hη, ← hθ]
  ring

end

end MarkovScattering.Spacetime
