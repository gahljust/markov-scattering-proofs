import MarkovScattering.SpacetimeVelocityJump
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite redraw grids for the two-phase velocity-jump chain

For N equal axial cells, the chain streams at the left endpoints and redraws
uniformly across the cells. The shifted positive generator eigenvalue for this
finite chain is bracketed within one cell's momentum spacing of the continuum
shell energy. A telescoping sum supplies the bound directly.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open Set
open scoped BigOperators

/-- The left endpoint of the axial cell numbered i, with the right boundary at i=N. -/
def axialGridNode (N i : ℕ) : ℝ := -1 + 2 * (i : ℝ) / (N : ℝ)

def axialGridRedraw (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i ∈ Finset.range N, f i

abbrev AxialGridObservable := (ℕ → ℝ) × (ℕ → ℝ)

/-- The two-phase generator on the N axial directions, tested at indices i<N. -/
def axialGridTiltedGenerator (N : ℕ) (γ q : ℝ) (f : AxialGridObservable) :
    AxialGridObservable :=
  (fun i => γ * (f.2 i - f.1 i) + q * axialGridNode N i * f.1 i,
   fun i => γ * (axialGridRedraw N f.1 - f.2 i) + q * axialGridNode N i * f.2 i)

def IsPositiveAxialGridEigenpair (N : ℕ) (γ q E : ℝ) (f : AxialGridObservable) : Prop :=
  ∀ i < N,
    0 < f.1 i ∧ 0 < f.2 i ∧
    (axialGridTiltedGenerator N γ q f).1 i = (E - γ) * f.1 i ∧
    (axialGridTiltedGenerator N γ q f).2 i = (E - γ) * f.2 i

private theorem axialGridNode_mem {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    axialGridNode N i ∈ Icc (-1 : ℝ) 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  constructor
  · have h : 0 ≤ 2 * (i : ℝ) / (N : ℝ) := by positivity
    unfold axialGridNode
    linarith only [h]
  · have h : 2 * (i : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hN']
      linarith only [hi']
    unfold axialGridNode
    linarith only [h]

private theorem axialGridNode_succ (N i : ℕ) :
    axialGridNode N (i + 1) = axialGridNode N i + 2 / (N : ℝ) := by
  simp only [axialGridNode, Nat.cast_add, Nat.cast_one, mul_add, add_div]
  ring

private theorem axialGridDoppler_pos {N i : ℕ} {E q : ℝ} (hN : 0 < N) (hi : i ≤ N)
    (hq : 0 ≤ q) (hE : q < E) : 0 < E - q * axialGridNode N i := by
  have hprod := mul_le_mul_of_nonneg_left (axialGridNode_mem hN hi).2 hq
  linarith only [hprod, hE]

private theorem telescoping_nat (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (f (i + 1) - f i)) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private theorem axialGrid_mixed_exact {N : ℕ} {E q : ℝ}
    (hN : 0 < N) (hq : 0 ≤ q) (hE : q < E) :
    axialGridRedraw N
      (fun i => 1 / ((E - q * axialGridNode N i) * (E - q * axialGridNode N (i + 1)))) =
        1 / (E ^ 2 - q ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hEpos := hq.trans_lt hE
  let F (i : ℕ) : ℝ := axialGridNode N i / (2 * E * (E - q * axialGridNode N i))
  have hterm : ∀ i ∈ Finset.range N,
      (N : ℝ)⁻¹ *
        (1 / ((E - q * axialGridNode N i) * (E - q * axialGridNode N (i + 1)))) =
        F (i + 1) - F i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hleft := axialGridDoppler_pos hN hi'.le hq hE
    have hright := axialGridDoppler_pos hN hi' hq hE
    dsimp [F]
    field_simp [hN'.ne', hEpos.ne', hleft.ne', hright.ne']
    rw [axialGridNode_succ]
    field_simp [hN'.ne']
    ring
  unfold axialGridRedraw
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, telescoping_nat]
  have hfirst : axialGridNode N 0 = -1 := by simp [axialGridNode]
  have hlast : axialGridNode N N = 1 := by
    unfold axialGridNode
    rw [mul_div_assoc, div_self hN'.ne']
    ring
  have hm : 0 < E - q := sub_pos.mpr hE
  have hp : 0 < E + q := by positivity
  dsimp [F]
  rw [hfirst, hlast, show E ^ 2 - q ^ 2 = (E - q) * (E + q) by ring]
  field_simp [hEpos.ne', hm.ne', hp.ne']
  ring

private def axialGridResolvent (N : ℕ) (q E : ℝ) : ℝ :=
  axialGridRedraw N (fun i => 1 / (E - q * axialGridNode N i) ^ 2)

private theorem axialGridResolvent_bracket {N : ℕ} {E q : ℝ}
    (hN : 0 < N) (hq : 0 ≤ q) (hE : q < E) :
    axialGridResolvent N q E ≤ 1 / (E ^ 2 - q ^ 2) ∧
    1 / (E ^ 2 - q ^ 2) ≤ axialGridResolvent N q (E - 2 * q / (N : ℝ)) := by
  rw [← axialGrid_mixed_exact hN hq hE]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hnode (i : ℕ) :
      E - 2 * q / (N : ℝ) - q * axialGridNode N i = E - q * axialGridNode N (i + 1) := by
    rw [axialGridNode_succ]
    ring
  have horder (i : ℕ) :
      E - q * axialGridNode N (i + 1) ≤ E - q * axialGridNode N i := by
    rw [← hnode]
    have hd : 0 ≤ 2 * q / (N : ℝ) := by positivity
    linarith only [hd]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hl := axialGridDoppler_pos hN hi'.le hq hE
    have hr := axialGridDoppler_pos hN hi' hq hE
    rw [one_div_le_one_div (pow_pos hl _) (mul_pos hl hr), pow_two]
    exact mul_le_mul_of_nonneg_left (horder i) hl.le
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hl := axialGridDoppler_pos hN hi'.le hq hE
    have hr := axialGridDoppler_pos hN hi' hq hE
    rw [hnode, one_div_le_one_div (mul_pos hl hr) (pow_pos hr _), pow_two]
    exact mul_le_mul_of_nonneg_right (horder i) hr.le

private theorem axialGrid_eigenpair_of_resolvent {N : ℕ} {E γ q : ℝ}
    (hN : 0 < N) (hγ : 0 < γ) (hq : 0 ≤ q) (hE : q < E)
    (hr : axialGridResolvent N q E = 1 / γ ^ 2) :
    ∃ f : AxialGridObservable, IsPositiveAxialGridEigenpair N γ q E f := by
  let f : AxialGridObservable :=
    (fun i => 1 / (E - q * axialGridNode N i) ^ 2,
     fun i => 1 / (γ * (E - q * axialGridNode N i)))
  refine ⟨f, ?_⟩
  intro i hi
  have hD := axialGridDoppler_pos hN hi.le hq hE
  refine ⟨one_div_pos.mpr (pow_pos hD _), one_div_pos.mpr (mul_pos hγ hD), ?_, ?_⟩
  · simp only [axialGridTiltedGenerator, f]
    field_simp [hγ.ne', hD.ne']
    ring
  · change γ * (axialGridResolvent N q E - f.2 i) + q * axialGridNode N i * f.2 i =
      (E - γ) * f.2 i
    rw [hr]
    dsimp [f]
    field_simp [hγ.ne', hD.ne']
    ring

/-- A sufficiently fine finite grid has a positive shifted eigenvalue within one
cell's momentum width of the continuum energy. At zero momentum the bound is exact. -/
theorem axialGrid_shell_error {N : ℕ} {γ q : ℝ}
    (hN : 0 < N) (hγ : 0 < γ) (hq : 0 ≤ q)
    (hmesh : q + 2 * q / (N : ℝ) < Real.sqrt (γ ^ 2 + q ^ 2)) :
    ∃ E : ℝ, Real.sqrt (γ ^ 2 + q ^ 2) - 2 * q / (N : ℝ) ≤ E ∧
      E ≤ Real.sqrt (γ ^ 2 + q ^ 2) ∧
      ∃ f : AxialGridObservable, IsPositiveAxialGridEigenpair N γ q E f := by
  let Econt := Real.sqrt (γ ^ 2 + q ^ 2)
  let δ := 2 * q / (N : ℝ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hlo : q < Econt - δ := by linarith only [hmesh]
  have hhi : q < Econt := by linarith only [hmesh, hδ]
  have hle : Econt - δ ≤ Econt := by linarith only [hδ]
  have hmass : Econt ^ 2 - q ^ 2 = γ ^ 2 := (axialVelocityJump_shell γ q hγ).2.1
  have hbracket := axialGridResolvent_bracket hN hq hhi
  rw [hmass] at hbracket
  have hcontinuous : ContinuousOn (axialGridResolvent N q) (Icc (Econt - δ) Econt) := by
    unfold axialGridResolvent axialGridRedraw
    apply continuousOn_const.mul
    apply continuousOn_finset_sum
    intro i hi
    apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
    intro E hE
    exact pow_ne_zero _ (axialGridDoppler_pos hN (Finset.mem_range.mp hi).le hq
      (hlo.trans_le hE.1)).ne'
  obtain ⟨E, hE, hroot⟩ := intermediate_value_Icc' hle hcontinuous hbracket
  exact ⟨E, hE.1, hE.2, axialGrid_eigenpair_of_resolvent hN hγ hq
    (hlo.trans_le hE.1) hroot⟩

/-- At zero tilt every finite redraw grid gives the exact rest energy. -/
theorem axialGrid_rest_eigenpair {N : ℕ} {γ : ℝ} (hN : 0 < N) (hγ : 0 < γ) :
    ∃ f : AxialGridObservable, IsPositiveAxialGridEigenpair N γ 0 γ f := by
  have hpos : 0 < Real.sqrt (γ ^ 2 + (0 : ℝ) ^ 2) := by positivity
  obtain ⟨E, hlo, hhi, f, hf⟩ :=
    axialGrid_shell_error hN hγ (by norm_num : (0 : ℝ) ≤ 0) (by simpa using hpos)
  have hE : E = γ := by
    norm_num [Real.sqrt_sq hγ.le] at hlo hhi
    exact le_antisymm hhi hlo
  exact ⟨f, hE ▸ hf⟩

end

end MarkovScattering.Spacetime
