import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-! Random-scan product of order clocks for a fixed charged tree skeleton. -/
namespace MarkovScattering.ParticleChargeTree

open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]
variable [∀ i, DecidableEq (A i)]

/-- Push a local transition forward by replacing exactly one line state. -/
def coordinateStep (P : (i : I) → A i → A i → ℝ) (i : I)
    (x y : (j : I) → A j) : ℝ :=
  ∑ b : A i, if Function.update x i b = y then P i (x i) b else 0

/-- First choose a line, then make its own transition. -/
def scanKernel (r : I → ℝ) (P : (i : I) → A i → A i → ℝ)
    (x y : (j : I) → A j) : ℝ :=
  ∑ i, r i * coordinateStep P i x y

theorem scanKernel_stochastic (r : I → ℝ) (P : (i : I) → A i → A i → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hp : ∀ i x y, 0 ≤ P i x y) (hn : ∀ i x, ∑ y, P i x y = 1) :
    (∀ x y, 0 ≤ scanKernel r P x y) ∧ (∀ x, ∑ y, scanKernel r P x y = 1) := by
  constructor
  · intro x y
    unfold scanKernel coordinateStep
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (Finset.sum_nonneg fun b _ => ?_)
    split_ifs
    · exact hp _ _ _
    · exact le_rfl
  · intro x
    unfold scanKernel coordinateStep
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h (i : I) : (∑ y : (j : I) → A j, ∑ b : A i,
      if Function.update x i b = y then P i (x i) b else 0) = 1 := by
      rw [Finset.sum_comm]
      simpa using hn i (x i)
    simp_rw [h, mul_one]
    exact hs

/-- The actual sum over all replacements is a point entry times the test
that every unchosen coordinate agrees. -/
theorem coordinateStep_eq (P : (i : I) → A i → A i → ℝ) (i : I)
    (x y : (j : I) → A j) :
    coordinateStep P i x y = if Function.update x i (y i) = y then P i (x i) (y i) else 0 := by
  unfold coordinateStep
  apply Finset.sum_eq_single (y i)
  · intro b _ hb
    have he : Function.update x i b ≠ y := by
      intro h
      apply hb
      simpa using congrFun h i
    simp [he]
  · simp

def jointOdds (μ : (i : I) → A i → ℝ) (x : (i : I) → A i) : ℝ :=
  ∏ i, μ i (x i)

theorem scanKernel_detailedBalance (r : I → ℝ) (P : (i : I) → A i → A i → ℝ)
    (μ : (i : I) → A i → ℝ)
    (hμ : ∀ i x y, μ i x * P i x y = μ i y * P i y x)
    (x y : (i : I) → A i) :
    jointOdds μ x * scanKernel r P x y = jointOdds μ y * scanKernel r P y x := by
  unfold scanKernel
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Function.update x i (y i) = y ↔ Function.update y i (x i) = x := by
    have h (f g : (j : I) → A j) :
        Function.update f i (g i) = g → Function.update g i (f i) = f := by
      intro h
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simpa [Function.update_of_ne hj] using (congrFun h j).symm
    exact ⟨h x y, h y x⟩
  rw [coordinateStep_eq, coordinateStep_eq]
  by_cases h : Function.update y i (x i) = x
  · simp only [if_pos h, if_pos (he.mpr h)]
    have hprod : (∏ j ∈ Finset.univ.erase i, μ j (x j)) =
        ∏ j ∈ Finset.univ.erase i, μ j (y j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := (Finset.mem_erase.mp hj).1
      have hxy : y j = x j := by
        simpa [Function.update_of_ne hj'] using congrFun h j
      rw [hxy]
    unfold jointOdds
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hprod]
    calc
      _ = (μ i (x i) * P i (x i) (y i)) * (r i * ∏ j ∈ Finset.univ.erase i, μ j (y j)) := by ac_rfl
      _ = _ := by rw [hμ]; ac_rfl
  · simp [h, (not_congr he).mpr h]

theorem scanKernel_stationary (r : I → ℝ) (P : (i : I) → A i → A i → ℝ)
    (μ : (i : I) → A i → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hp : ∀ i x y, 0 ≤ P i x y) (hn : ∀ i x, ∑ y, P i x y = 1)
    (hμ : ∀ i x y, μ i x * P i x y = μ i y * P i y x)
    (y : (i : I) → A i) :
    (∑ x, jointOdds μ x * scanKernel r P x y) = jointOdds μ y := by
  simp_rw [scanKernel_detailedBalance r P μ hμ _ y]
  rw [← Finset.mul_sum, (scanKernel_stochastic r P hr hs hp hn).2 y, mul_one]

omit [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem jointOdds_ratio (μ : (i : I) → A i → ℝ) (terminal empty : (i : I) → A i) :
    jointOdds μ terminal / jointOdds μ empty =
      ∏ i, μ i (terminal i) / μ i (empty i) := by
  rw [jointOdds, jointOdds, Finset.prod_div_distrib]

omit [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
/-- The local terminal readings can be normalized independently and then
multiplied. For an allocation clock each local factor is a prefix product. -/
theorem terminal_product (μ : (i : I) → A i → ℝ) (terminal empty : (i : I) → A i)
    (scale coeff : I → ℝ) (hs : ∀ i, scale i ≠ 0)
    (h : ∀ i, μ i (terminal i) / μ i (empty i) = scale i * coeff i) :
    (jointOdds μ terminal / jointOdds μ empty) / (∏ i, scale i) = ∏ i, coeff i := by
  rw [jointOdds_ratio]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ => hs i)]

end
end MarkovScattering.ParticleChargeTree
