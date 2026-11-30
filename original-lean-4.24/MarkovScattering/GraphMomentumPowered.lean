import MarkovScattering.GraphMomentumFlatLoops
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! A sufficient, dimension-dependent power count for removing the lattice
spacing under all independent momentum integrals. Tree lines keep unit power.
The chord powers are explicit ultraviolet regulators when the model requires them. -/

namespace MarkovScattering.GraphMomentum.Powered
noncomputable section
open MeasureTheory Lattice Filter Topology
variable {D : Type*} [Fintype D]

def coefficient (m : ℝ) := min (m^2) ((2/Real.pi)^2)

theorem coefficient_pos {m : ℝ} (hm : 0 < m) : 0 < coefficient m := by
  unfold coefficient
  exact lt_min (sq_pos_of_pos hm) (by positivity)

def envelope (m : ℝ) (p : ℕ) (k : D → ℝ) := ((coefficient m)⁻¹ * (1+‖k‖^2)⁻¹)^p

theorem envelope_integrable (m : ℝ) (p : ℕ) (hp : Fintype.card D < 2*p) :
    Integrable (envelope (D := D) m p) := by
  have hd : (Module.finrank ℝ (D → ℝ) : ℝ) < 2*(p : ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact_mod_cast hp
  have hh := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (D → ℝ))) hd
  have h (k : D → ℝ) : (1+‖k‖^2)^(-(2*(p:ℝ))/2) = ((1+‖k‖^2)⁻¹)^p := by
    rw [show -(2*(p:ℝ))/2 = -(p:ℝ) by ring,Real.rpow_neg (by positivity),Real.rpow_natCast,inv_pow]
  change Integrable (fun k : D → ℝ => ((coefficient m)⁻¹ * (1+‖k‖^2)⁻¹)^p)
  simpa only [mul_pow,h] using hh.const_mul ((coefficient m)⁻¹ ^ p)

private theorem sup_sq_le (k : D → ℝ) : ‖k‖^2 ≤ ∑ j, (k j)^2 := by
  have hn : 0 ≤ ∑ j, (k j)^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hr : ‖k‖ ≤ Real.sqrt (∑ j, (k j)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    apply Real.le_sqrt_of_sq_le
    simpa [Real.norm_eq_abs] using (Finset.single_le_sum (fun i _ => sq_nonneg (k i)) (Finset.mem_univ j))
  nlinarith [Real.sq_sqrt hn, norm_nonneg k, Real.sqrt_nonneg (∑ j, (k j)^2)]

theorem flatLine_bound {m a : ℝ} (hm : 0 < m) (k : D → ℝ) (hk : ∀ j, |a*k j| ≤ Real.pi) :
    flatLine m a k ≤ (coefficient m)⁻¹ * (1+‖k‖^2)⁻¹ := by
  have h₀ := coefficient_pos hm
  have hsum : (2/Real.pi)^2 * ∑ j,(k j)^2 ≤ ∑ j,(k j*Real.sinc (a*k j/2))^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := FlatLoops.sinc_lower (a*k j/2) (by simpa [abs_div] using
      (div_le_div_of_nonneg_right (hk j) (by norm_num : (0:ℝ)≤2)))
    have h2 : (2/Real.pi)^2 ≤ Real.sinc (a*k j/2)^2 := by gcongr
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (k j)) (sub_nonneg.mpr h2)]
  rw [← mul_inv]
  unfold flatLine
  apply inv_anti₀ (mul_pos h₀ (by positivity))
  have hc := min_le_right (m^2) ((2/Real.pi)^2)
  have hm' := min_le_left (m^2) ((2/Real.pi)^2)
  have hsq := sup_sq_le k
  have h' : coefficient m*‖k‖^2 ≤ (2/Real.pi)^2 * ∑ j,(k j)^2 := by
    exact mul_le_mul hc hsq (sq_nonneg _) (sq_nonneg _)
  change coefficient m ≤ m^2 at hm'
  linarith [show coefficient m*(1+‖k‖^2) = coefficient m + coefficient m*‖k‖^2 by ring]

variable {C I : Type*} [Fintype C] [Fintype I]

def box (a : ℝ) : Set (C → D → ℝ) := {r | ∀ j d, |a*r j d| ≤ Real.pi}

theorem measurable_box (a : ℝ) : MeasurableSet (box (C := C) (D := D) a) := by
  simp only [box,Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun d => measurableSet_le (by fun_prop) measurable_const

def graphWeight (mt : I → ℝ) (mc : C → ℝ) (p : C → ℕ)
    (P : I → (C → D → ℝ) → (D → ℝ)) (a : ℝ) (r : C → D → ℝ) :=
  (∏ i, flatLine (mt i) a (P i r)) * ∏ j, (flatLine (mc j) a (r j))^(p j)

private theorem graph_continuous (mt : I → ℝ) (mc : C → ℝ) (p : C → ℕ) (P : I → (C → D → ℝ) → D → ℝ)
    (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j) (hP : ∀ i, Continuous (P i)) :
    Continuous (fun x : ℝ × (C → D → ℝ) => graphWeight mt mc p P x.1 x.2) := by
  apply Continuous.mul
  · exact continuous_finset_prod _ (fun i _ =>
      (continuous_flatLine (ht i)).comp (continuous_fst.prodMk ((hP i).comp continuous_snd)))
  · exact continuous_finset_prod _ (fun j _ =>
      ((continuous_flatLine (hc j)).comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))).pow _)

private theorem dominated (mt : I → ℝ) (mc : C → ℝ) (p : C → ℕ) (P : I → (C → D → ℝ) → D → ℝ)
    (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j) (a : ℝ) (r : C → D → ℝ) :
    ‖(box a).indicator (graphWeight mt mc p P a) r‖ ≤
      (∏ i, ((mt i)^2)⁻¹) * ∏ j, envelope (mc j) (p j) (r j) := by
  classical
  by_cases h : r ∈ box a
  · rw [Set.indicator_of_mem h,Real.norm_eq_abs]
    have ht₀ (i : I) := (flatLine_pos (ht i) a (P i r)).le
    have hc₀ (j : C) := pow_nonneg (flatLine_pos (hc j) a (r j)).le (p j)
    unfold graphWeight
    rw [abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => ht₀ i) (Finset.prod_nonneg fun j _ => hc₀ j))]
    exact mul_le_mul (Finset.prod_le_prod (fun i _ => ht₀ i) (fun i _ => flatLine_le (ht i) _ _))
      (Finset.prod_le_prod (fun j _ => hc₀ j) (fun j _ =>
        pow_le_pow_left₀ (flatLine_pos (hc j) a (r j)).le (flatLine_bound (hc j) (r j) (h j)) _))
      (Finset.prod_nonneg fun j _ => hc₀ j) (by positivity)
  · rw [Set.indicator_of_notMem h,norm_zero]
    have hp (j : C) : 0 ≤ envelope (mc j) (p j) (r j) := by
      have := coefficient_pos (hc j)
      unfold envelope
      positivity
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hp j)

/-- With 2p>d on each independent chord the full unbounded d-dimensional
integral is the limit of its lattice-regulated integrals, at every loop order. -/
theorem remove_spacing (mt : I → ℝ) (mc : C → ℝ) (p : C → ℕ) (P : I → (C → D → ℝ) → D → ℝ)
    (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j) (hP : ∀ i, Continuous (P i))
    (hp : ∀ j, Fintype.card D < 2*p j) :
    Tendsto (fun a => ∫ r in box a, graphWeight mt mc p P a r) (𝓝 (0:ℝ))
      (𝓝 (∫ r, graphWeight mt mc p P 0 r)) := by
  have hcont := graph_continuous mt mc p P ht hc hP
  simp_rw [← integral_indicator (measurable_box _)]
  apply tendsto_integral_filter_of_dominated_convergence
      (fun r => (∏ i, ((mt i)^2)⁻¹) * ∏ j, envelope (mc j) (p j) (r j))
  · exact .of_forall (fun a => ((hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).indicator (measurable_box a))
  · exact .of_forall (fun a => ae_of_all _ (dominated mt mc p P ht hc a))
  · exact (Integrable.fintype_prod (μ := fun _ => volume) (fun j => envelope_integrable (mc j) (p j) (hp j))).const_mul _
  · apply ae_of_all
    intro r
    apply ((hcont.comp (continuous_id.prodMk (continuous_const (y := r)))).continuousAt.tendsto (x := 0)).congr'
    have hev : ∀ᶠ a in 𝓝 (0:ℝ), r ∈ box a := by
      apply Filter.eventually_all.mpr
      intro j
      exact FlatLoops.eventually_in_box (r j)
    filter_upwards [hev] with a ha
    simp [Set.indicator_of_mem ha]

end
end MarkovScattering.GraphMomentum.Powered
