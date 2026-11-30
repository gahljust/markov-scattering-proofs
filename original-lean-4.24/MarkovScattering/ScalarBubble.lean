import MarkovScattering.GraphLaplace
import Mathlib.Tactic.FieldSimp

/-! The two-parallel-edge graph at zero injected energy. Its normalized
return is an actual loop-energy integral with fixed positive line energies. -/

namespace MarkovScattering.ScalarBubble
noncomputable section
open MeasureTheory Filter Topology

def line (a k : ℝ) : ℝ := 2*a / (a^2+k^2)

private theorem den_pos {a : ℝ} (ha : 0 < a) (k : ℝ) : 0 < a^2+k^2 := by
  positivity

private theorem rescale {a : ℝ} (ha : 0 < a) (k : ℝ) :
    line a k = (2/a) * (1+(k/a)^2)⁻¹ := by
  unfold line
  field_simp [ha.ne', (den_pos ha k).ne']

theorem line_integrable {a : ℝ} (ha : 0 < a) : Integrable (line a) := by
  change Integrable (fun k => line a k)
  simpa only [rescale ha] using
    (integrable_inv_one_add_sq.comp_div ha.ne').const_mul (2/a)

theorem line_integral {a : ℝ} (ha : 0 < a) : (∫ k, line a k) = 2*Real.pi := by
  simp_rw [rescale ha]
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1+t^2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
  field_simp

def loopIntegral (a b : ℝ) : ℝ := (∫ k, line a k * line b k) / (2*Real.pi)

private theorem partial_fractions {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (k : ℝ) :
    line a k * line b k = (2*b*line a k - 2*a*line b k) / (b^2-a^2) := by
  have hd : b^2-a^2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hn.symm)
  unfold line
  field_simp [(den_pos ha k).ne',(den_pos hb k).ne',hd]
  ring

private theorem unequal_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) :
    loopIntegral a b = 2/(a+b) := by
  unfold loopIntegral
  simp_rw [partial_fractions ha hb hn]
  rw [integral_div, integral_sub ((line_integrable ha).const_mul _) ((line_integrable hb).const_mul _),
    integral_const_mul,integral_const_mul,line_integral ha,line_integral hb,sq_sub_sq]
  field_simp [sub_ne_zero.mpr hn.symm,Real.pi_ne_zero,(show a+b ≠ 0 by positivity),
    (show b+a ≠ 0 by positivity)]
  ring

private theorem integral_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (loopIntegral a) b := by
  apply ContinuousAt.div_const
  apply continuousAt_of_dominated (bound := fun k => line a k * (4/b))
  · filter_upwards [lt_mem_nhds hb] with c hc
    have h : Continuous (fun k => line a k * line c k) := by
      unfold line
      fun_prop (disch := intros; positivity)
    exact h.aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (show b/2 < b by linarith)] with c hc
    filter_upwards with k
    have hc₀ : 0 < c := by linarith
    have ha₀ : 0 ≤ line a k := div_nonneg (by positivity) (den_pos ha k).le
    have hp₀ : 0 ≤ line c k := div_nonneg (by positivity) (den_pos hc₀ k).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha₀ hp₀)]
    apply mul_le_mul_of_nonneg_left _ ha₀
    change (2*c)/(c^2+k^2) ≤ 4/b
    rw [div_le_div_iff₀ (den_pos hc₀ k) hb]
    nlinarith [mul_pos hc₀ (show 0 < 2*c-b by linarith), sq_nonneg k]
  · exact (line_integrable ha).mul_const _
  · filter_upwards with k
    unfold line
    fun_prop (disch := exact (den_pos hb k).ne')

/-- A Euclidean loop-energy integral, including the coincident-energy case
where partial fractions alone would divide by zero. -/
theorem loop_integral_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : loopIntegral a b = 2/(a+b) := by
  by_cases he : a = b
  · subst b
    have hEq : (loopIntegral a) =ᶠ[𝓝[>] a] (fun c : ℝ => 2/(a+c)) := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact unequal_integral ha (ha.trans hc) (ne_of_lt hc)
    have h := (integral_continuous ha ha).continuousWithinAt (s := Set.Ioi a)
    have target : ContinuousAt (fun c : ℝ => 2/(a+c)) a := by fun_prop (disch := positivity)
    exact tendsto_nhds_unique (h.tendsto.congr' hEq) target.continuousWithinAt.tendsto
  · exact unequal_integral ha hb he

def network (a b : ℝ) : EdgeJobs.Network 2 Bool where
  source _ := 0
  target _ := 1
  energy e := if e then a else b

private theorem connected (a b : ℝ) : (network a b).graph.Preconnected := by
  have edge : (network a b).graph.Adj 0 1 := ⟨by decide, true, Or.inl ⟨rfl,rfl⟩⟩
  intro x y
  fin_cases x <;> fin_cases y
  · rfl
  · exact edge.reachable
  · exact edge.symm.reachable
  · rfl

private theorem energy_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : Bool) :
    0 < (network a b).energy e := by cases e <;> assumption

private theorem cut_single (a b : ℝ) (x : Fin 2) : (network a b).cut {x} = a+b := by
  fin_cases x <;> simp [EdgeJobs.Network.cut,EdgeJobs.Network.crossing,network]

private theorem ordering (a b : ℝ) : rootOrderSum (network a b).cut Finset.univ = 2/(a+b) := by
  let D := (network a b).cut
  have one (x : Fin 2) : orderSum D {x} = (a+b)⁻¹ := by
    rw [orderSum_delete D _ (Finset.singleton_nonempty x)]
    simp [D,cut_single,one_div]
  have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [rootOrderSum_delete D _ Finset.univ_nonempty,Fin.sum_univ_two,h₀,h₁,one,one]
  ring

/-- The loop measure and its normalization are explicit. The graph's return
alone is scale-free; the two supplied line energies set the dimensional answer. -/
theorem trace_eq_loop_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let G := network a b
    wordTraceReturn (by decide : 0 < 2) G.cut G.scale (G.positiveSlacks (by decide) (connected a b) (energy_pos ha hb))
      (fun S _ _ => G.upper (fun e => (energy_pos ha hb e).le) S) = 1 + G.scale * loopIntegral a b := by
  dsimp only
  rw [(network a b).graph_trace_return (by decide : 2 ≤ 2) (connected a b) (energy_pos ha hb), ordering, loop_integral_eq ha hb]
  norm_num

theorem return_five {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let G := network a b
    wordTraceReturn (by decide : 0 < 2) G.cut G.scale (G.positiveSlacks (by decide) (connected a b) (energy_pos ha hb))
      (fun S _ _ => G.upper (fun e => (energy_pos ha hb e).le) S) = 5 := by
  dsimp only
  rw [trace_eq_loop_integral ha hb,loop_integral_eq ha hb]
  simp [EdgeJobs.Network.scale,network]
  field_simp [show a+b ≠ 0 by positivity]
  ring

end
end MarkovScattering.ScalarBubble
