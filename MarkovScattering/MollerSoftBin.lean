import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Coefficients of a common leading soft factor in a normalized spin asymmetry.
At fixed kinematics the two rates have the same multiplicative soft factor.
A finite bin aggregates hard rates before forming their ratio. -/

open scoped BigOperators

/-- The coefficient of the common logarithm in the expanded ratio at one hard point. -/
theorem MarkovScattering.MollerSoft.fixedPointCancellation
    (N D B : ℝ) (hD : D ≠ 0) : B * N / D - N * (B * D) / D ^ 2 = 0 := by
  field_simp
  ring

/-- The binned slope equals a sum of pairwise differences in hard asymmetry and radiator,
weighted by pairs of hard rates. The inputs use a common photon measurement and no recoil. -/
theorem MarkovScattering.MollerSoft.binPairDifferences
    {ι : Type*} (s : Finset ι) (w A B : ι → ℝ) (hw : (∑ i ∈ s, w i) ≠ 0) :
    (∑ i ∈ s, w i * A i * B i) / (∑ i ∈ s, w i) -
      (∑ i ∈ s, w i * A i) * (∑ i ∈ s, w i * B i) / (∑ i ∈ s, w i) ^ 2 =
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (A i - A j) * (B i - B j)) /
      (2 * (∑ i ∈ s, w i) ^ 2) := by
  have hterm (i j : ι) :
      w i * w j * (A i - A j) * (B i - B j) =
      (w i * A i * B i) * w j - (w i * A i) * (w j * B j) -
      (w i * B i) * (w j * A j) + w i * (w j * A j * B j) := by ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  field_simp
  ring
