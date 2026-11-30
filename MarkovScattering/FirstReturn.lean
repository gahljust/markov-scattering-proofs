import MarkovScattering.TraceKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! The positive-time first-return distribution and its first moment, on a chain
and on its true first-hit trace. -/

namespace MarkovScattering.FiniteReturn

open Filter Topology

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Probability that the first return occurs on step `n+1`: survive `n` steps,
then take one transition to the root. -/
def firstReturnMass (P : Ω → Ω → ℝ) (r : Ω) (n : ℕ) : ℝ :=
  ∑ x, beforeReturn P r n x * P x r

def survival (P : Ω → Ω → ℝ) (r : Ω) (n : ℕ) : ℝ :=
  ∑ x, beforeReturn P r n x

/-- Return time in ordinary step units of the supplied transition matrix. -/
def expectedFirstReturn (P : Ω → Ω → ℝ) (r : Ω) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * firstReturnMass P r n

private theorem survival_balance (P : Ω → Ω → ℝ) (r : Ω) (hrow : ∀ x, ∑ y, P x y = 1) (n : ℕ) :
    survival P r (n+1) + firstReturnMass P r n = survival P r n := by
  let incoming (y : Ω) := ∑ x, beforeReturn P r n x * P x y
  calc
    _ = (∑ y, if y = r then 0 else incoming y) + ∑ y, (if y = r then incoming y else 0) := by
      simp [survival, firstReturnMass, beforeReturn, evolve, killedStep, incoming]
    _ = ∑ y, incoming y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      split <;> simp
    _ = _ := sum_push P hrow _

namespace RootedChain

variable (M : RootedChain Ω)

theorem survival_hasSum :
    HasSum (survival M.P M.root) ((∑ x, M.mass x) / M.mass M.root) := by
  have h := hasSum_sum (s := Finset.univ) (fun x (_ : x ∈ Finset.univ) =>
    hasSum_beforeReturn M.root M.mass M.nonneg M.rowSum (fun z => (M.positive z).le)
      (M.positive M.root) M.stationary M.toRoot x)
  change HasSum (fun n => ∑ x, beforeReturn M.P M.root n x) _
  simpa only [div_eq_mul_inv, Finset.sum_mul] using h

theorem firstReturnMass_nonneg (n : ℕ) : 0 ≤ firstReturnMass M.P M.root n :=
  Finset.sum_nonneg fun x _ => mul_nonneg (beforeReturn_nonneg M.nonneg _ n x) (M.nonneg _ _)

theorem firstReturnMass_hasSum : HasSum (firstReturnMass M.P M.root) 1 := by
  have partialSums (N : ℕ) :
      (∑ n ∈ Finset.range N, firstReturnMass M.P M.root n) + survival M.P M.root N = 1 := by
    induction N with
    | zero => simp [survival, beforeReturn, evolve]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, add_comm (firstReturnMass ..),
        survival_balance M.P M.root M.rowSum, ih]
  apply (hasSum_iff_tendsto_nat_of_nonneg M.firstReturnMass_nonneg _).2
  have he (N : ℕ) : (∑ n ∈ Finset.range N, firstReturnMass M.P M.root n) =
      1 - survival M.P M.root N := by linarith [partialSums N]
  simp_rw [he]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub M.survival_hasSum.summable.tendsto_atTop_zero

/-- For a decreasing summable tail, `n * tail n` tends to zero. The last half of
the first `n` terms bounds this quantity by twice the mass of that half. -/
private theorem weighted_survival_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * survival M.P M.root n) atTop (𝓝 0) := by
  let s := survival M.P M.root
  let partialSum (n : ℕ) := ∑ j ∈ Finset.range n, s j
  have hs (n : ℕ) : 0 ≤ s n := Finset.sum_nonneg fun x _ => beforeReturn_nonneg M.nonneg _ n x
  have anti : Antitone s := by
    apply antitone_nat_of_succ_le
    intro n
    have h := survival_balance M.P M.root M.rowSum n
    change survival M.P M.root (n+1) ≤ survival M.P M.root n
    linarith [M.firstReturnMass_nonneg n]
  have bounds (n : ℕ) : (n : ℝ) * s n ≤ 2 * (partialSum n - partialSum (n/2)) := by
    have hl : n/2 ≤ n := by omega
    have hc : n ≤ 2 * (n - n/2) := by omega
    have hsum : ((n - n/2 : ℕ) : ℝ) * s n ≤ ∑ j ∈ Finset.Ico (n/2) n, s j := by
      calc
        _ = ∑ _j ∈ Finset.Ico (n/2) n, s n := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => anti (Finset.mem_Ico.mp hj).2.le
    rw [Finset.sum_Ico_eq_sub _ hl] at hsum
    have hcast : (n : ℝ) ≤ 2 * ((n - n/2 : ℕ) : ℝ) := by exact_mod_cast hc
    calc
      _ ≤ (2 * ((n - n/2 : ℕ) : ℝ)) * s n := mul_le_mul_of_nonneg_right hcast (hs n)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have H : Tendsto partialSum atTop (𝓝 ((∑ x, M.mass x) / M.mass M.root)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hs _).1 M.survival_hasSum
  apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (hs n)) bounds
  simpa only [Function.comp_def, sub_self, mul_zero] using
    (H.sub (H.comp (Nat.tendsto_div_const_atTop (n := 2) (by decide)))).const_mul 2

/-- Finite-state Kac formula, with the mean expressed as the normalized first
moment of the positive-time first-return law. -/
theorem expectedFirstReturn_eq :
    expectedFirstReturn M.P M.root = (∑ x, M.mass x) / M.mass M.root := by
  have moment (N : ℕ) :
      (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * firstReturnMass M.P M.root n) =
        (∑ n ∈ Finset.range N, survival M.P M.root n) - (N : ℝ) * survival M.P M.root N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_succ]
      have diff : firstReturnMass M.P M.root n = survival M.P M.root n - survival M.P M.root (n+1) := by
        linarith [survival_balance M.P M.root M.rowSum n]
      rw [diff]
      ring
  have hs (n : ℕ) : 0 ≤ survival M.P M.root n :=
    Finset.sum_nonneg fun x _ => beforeReturn_nonneg M.nonneg _ n x
  have sumLaw := (hasSum_iff_tendsto_nat_of_nonneg hs _).1 M.survival_hasSum
  unfold expectedFirstReturn
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (by positivity) (M.firstReturnMass_nonneg n)) _).2
  simp_rw [moment]
  simpa only [sub_zero] using sumLaw.sub M.weighted_survival_limit

theorem trace_expectedFirstReturn (B : Finset Ω) (hr : M.root ∈ B) :
    expectedFirstReturn (M.traceKernel B) ⟨M.root, hr⟩ = (∑ x ∈ B, M.mass x) / M.mass M.root := by
  simpa only [trace, Finset.sum_subtype B (fun _ => Iff.rfl)] using
    (M.trace B hr).expectedFirstReturn_eq

end RootedChain
end
end MarkovScattering.FiniteReturn
