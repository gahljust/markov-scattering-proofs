import MarkovScattering.GraphMomentumLatticeScale
import MarkovScattering.ScalarBubble
import Mathlib.MeasureTheory.Integral.Pi

/-! In one real momentum dimension every independent massive scalar chord
has an integrable envelope. This permits removal of the lattice spacing
inside the full loop integral, for arbitrarily many loops. -/

namespace MarkovScattering.GraphMomentum.FlatLoops
noncomputable section
open MeasureTheory Filter Topology Lattice

def line (m a k : ℝ) := flatLine m a (fun _ : Fin 1 => k)

@[simp] theorem line_zero (m k : ℝ) : line m 0 k = (m^2+k^2)⁻¹ := by simp [line,flatLine_zero]

theorem continuous_line {m : ℝ} (hm : 0 < m) : Continuous (fun x : ℝ × ℝ => line m x.1 x.2) :=
  (continuous_flatLine hm).comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))

def majorant (m k : ℝ) := (m^2 + ((2/Real.pi)*k)^2)⁻¹

theorem majorant_integrable {m : ℝ} (hm : 0 < m) : Integrable (majorant m) := by
  have h := ((ScalarBubble.line_integrable hm).comp_mul_left' (show 2/Real.pi ≠ 0 by positivity)).div_const (2*m)
  apply h.congr
  filter_upwards with k
  change ScalarBubble.line m (2/Real.pi*k)/(2*m) = majorant m k
  unfold ScalarBubble.line majorant
  field_simp [hm.ne']

theorem sinc_lower (x : ℝ) (hx : |x| ≤ Real.pi/2) : 2/Real.pi ≤ Real.sinc x := by
  have hsame : Real.sinc |x| = Real.sinc x := by
    rcases le_or_gt 0 x with h | h <;> simp [abs_of_nonneg,abs_of_neg,h]
  rw [← hsame]
  by_cases h : |x|=0
  · rw [h,Real.sinc_zero,div_le_one Real.pi_pos]
    exact Real.two_le_pi
  · rw [Real.sinc_of_ne_zero h,le_div_iff₀ (lt_of_le_of_ne (abs_nonneg x) (Ne.symm h))]
    exact Real.mul_le_sin (abs_nonneg x) hx

theorem line_le_majorant {m a k : ℝ} (hm : 0 < m) (hk : |a*k| ≤ Real.pi) :
    line m a k ≤ majorant m k := by
  have hs := sinc_lower (a*k/2) (by simpa [abs_div] using (div_le_div_of_nonneg_right hk (by norm_num : (0:ℝ)≤2)))
  have h₀ : 0 ≤ 2/Real.pi := by positivity
  have hs₂ : (2/Real.pi)^2 ≤ Real.sinc (a*k/2)^2 := by gcongr
  unfold line flatLine majorant
  simp only [Finset.univ_unique,Finset.sum_singleton]
  apply inv_anti₀ (by positivity)
  rw [mul_pow,mul_pow]
  nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hs₂)]

variable {C I : Type*} [Fintype C] [Fintype I]

/-- The variable on each chord ranges over a single Brillouin zone. -/
def box (a : ℝ) : Set (C → ℝ) := {r | ∀ j, |a*r j| ≤ Real.pi}

theorem measurable_box (a : ℝ) : MeasurableSet (box (C := C) a) := by
  simp only [box,Set.setOf_forall]
  exact MeasurableSet.iInter (fun j => measurableSet_le (by fun_prop) measurable_const)

def weights (mt : I → ℝ) (mc : C → ℝ) (P : I → (C → ℝ) → ℝ) (a : ℝ) (r : C → ℝ) : ℝ :=
  (∏ i, line (mt i) a (P i r)) * ∏ j, line (mc j) a (r j)

def domination (mt : I → ℝ) (mc : C → ℝ) (r : C → ℝ) : ℝ :=
  (∏ i, ((mt i)^2)⁻¹) * ∏ j, majorant (mc j) (r j)

theorem integrable_domination (mt : I → ℝ) (mc : C → ℝ) (hc : ∀ j, 0 < mc j) :
    Integrable (domination mt mc) :=
  (Integrable.fintype_prod (μ := fun _ => volume) (fun j => majorant_integrable (hc j))).const_mul _

theorem weights_continuous (mt : I → ℝ) (mc : C → ℝ) (P : I → (C → ℝ) → ℝ)
    (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j) (hP : ∀ i, Continuous (P i)) :
    Continuous (fun x : ℝ × (C → ℝ) => weights mt mc P x.1 x.2) := by
  apply Continuous.mul
  · apply continuous_finset_prod
    intro i _
    exact (continuous_line (ht i)).comp (continuous_fst.prodMk ((hP i).comp continuous_snd))
  · apply continuous_finset_prod
    intro j _
    exact (continuous_line (hc j)).comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

theorem bounded_on_box (mt : I → ℝ) (mc : C → ℝ) (P : I → (C → ℝ) → ℝ)
    (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j) (a : ℝ) (r : C → ℝ) :
    ‖(box a).indicator (weights mt mc P a) r‖ ≤ domination mt mc r := by
  classical
  by_cases h : r ∈ box a
  · rw [Set.indicator_of_mem h,Real.norm_eq_abs]
    have h₁ (i : I) : 0 ≤ line (mt i) a (P i r) := (flatLine_pos (ht i) _ _).le
    have h₂ (j : C) : 0 ≤ line (mc j) a (r j) := (flatLine_pos (hc j) _ _).le
    unfold weights domination
    rw [abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => h₁ i) (Finset.prod_nonneg fun j _ => h₂ j))]
    apply mul_le_mul
    · exact Finset.prod_le_prod (fun i _ => h₁ i) (fun i _ => flatLine_le (ht i) _ _)
    · exact Finset.prod_le_prod (fun j _ => h₂ j) (fun j _ => line_le_majorant (hc j) (h j))
    · exact Finset.prod_nonneg fun j _ => h₂ j
    · positivity
  · rw [Set.indicator_of_notMem h,norm_zero]
    unfold domination majorant
    positivity

theorem eventually_in_box (r : C → ℝ) : ∀ᶠ a in 𝓝 (0:ℝ), r ∈ box a := by
  apply Filter.eventually_all.mpr
  intro j
  have h : ContinuousAt (fun a : ℝ => |a*r j|) 0 := by fun_prop
  apply (h.tendsto.eventually_lt_const ?_).mono (fun _ h => h.le)
  simpa using Real.pi_pos

/-- The integrals are absolutely convergent both at finite spacing and in
the limit. Tree momenta can be any fixed continuous routing of the chords. -/
theorem weights_integrable (mt : I → ℝ) (mc : C → ℝ) (P : I → (C → ℝ) → ℝ)
    (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j) (hP : ∀ i, Continuous (P i)) (a : ℝ) :
    Integrable ((box a).indicator (weights mt mc P a)) := by
  apply (integrable_domination mt mc hc).mono'
  · exact (((weights_continuous mt mc P ht hc hP).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable).indicator (measurable_box a)
  · exact ae_of_all _ (bounded_on_box mt mc P ht hc a)

/-- Removing the spacing under the loop integrals, without a uniform bounded
momentum assumption. At spacing zero the integration domain is all of ℝ^C. -/
theorem remove_spacing (mt : I → ℝ) (mc : C → ℝ) (P : I → (C → ℝ) → ℝ)
    (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j) (hP : ∀ i, Continuous (P i)) :
    Tendsto (fun a => ∫ r in box a, weights mt mc P a r) (𝓝 (0:ℝ))
      (𝓝 (∫ r, weights mt mc P 0 r)) := by
  have hcont := weights_continuous mt mc P ht hc hP
  simp_rw [← integral_indicator (measurable_box _)]
  apply tendsto_integral_filter_of_dominated_convergence (domination mt mc)
  · exact .of_forall (fun a => (weights_integrable mt mc P ht hc hP a).aestronglyMeasurable)
  · exact .of_forall (fun a => ae_of_all _ (bounded_on_box mt mc P ht hc a))
  · exact integrable_domination mt mc hc
  · apply ae_of_all
    intro r
    have h := (hcont.comp (continuous_id.prodMk (continuous_const (y := r)))).continuousAt.tendsto (x := 0)
    apply h.congr'
    filter_upwards [eventually_in_box r] with a ha
    simp [Set.indicator_of_mem ha]

end
end MarkovScattering.GraphMomentum.FlatLoops
