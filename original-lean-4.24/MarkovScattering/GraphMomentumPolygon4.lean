import MarkovScattering.GraphMomentumFlatLoops
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Absolute convergence and removal of the lattice spacing for one-loop
massive scalar polygons with arbitrary fixed shifts of the loop momentum. -/

namespace MarkovScattering.GraphMomentum.Polygon
noncomputable section
open MeasureTheory Filter Topology Lattice FlatLoops
variable {D I : Type*} [Fintype D] [Fintype I]

/-- The momentum entering one coordinate of the lattice propagator. -/
def latticeMomentum (a k : ℝ) := k * Real.sinc (a*k/2)

private theorem latticeMomentum_eq_sin {a : ℝ} (ha : a ≠ 0) (k : ℝ) :
    latticeMomentum a k = (2/a) * Real.sin (a*k/2) := by
  by_cases hk : k = 0
  · simp [hk, latticeMomentum]
  unfold latticeMomentum
  rw [Real.sinc_of_ne_zero (by positivity : a*k/2 ≠ 0)]
  field_simp [ha, hk]

private theorem sin_sub_bound (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x-y| := by
  have h (z : ℝ) (_ : z ∈ (Set.univ : Set ℝ)) :
      HasDerivWithinAt Real.sin (Real.cos z) Set.univ z := (Real.hasDerivAt_sin z).hasDerivWithinAt
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (1 : ℝ)) h
      (fun z _ => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one z)
        (Set.mem_univ y) (Set.mem_univ x)

/-- A shift changes a lattice momentum by at most the physical shift. -/
theorem latticeMomentum_shift (a k q : ℝ) :
    |latticeMomentum a (k+q) - latticeMomentum a k| ≤ |q| := by
  by_cases ha : a = 0
  · simp [ha, latticeMomentum]
  rw [latticeMomentum_eq_sin ha, latticeMomentum_eq_sin ha, ← mul_sub, abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (sin_sub_bound _ _) (abs_nonneg _))
  rw [show a*(k+q)/2 - a*k/2 = a*q/2 by ring]
  simp only [abs_div, abs_mul, Nat.abs_ofNat]
  have hapos : 0 < |a| := abs_pos.mpr ha
  calc
    _ = |q| := by field_simp [hapos.ne']
    _ ≤ _ := le_rfl

private theorem sinc_lower (x : ℝ) (hx : |x| ≤ Real.pi/2) : 2/Real.pi ≤ Real.sinc x := by
  have hsame : Real.sinc |x| = Real.sinc x := by
    rcases le_or_gt 0 x with h | h <;> simp [abs_of_nonneg, abs_of_neg, h]
  rw [← hsame]
  by_cases h : |x| = 0
  · rw [h, Real.sinc_zero, div_le_one Real.pi_pos]
    exact Real.two_le_pi
  · rw [Real.sinc_of_ne_zero h, le_div_iff₀ (lt_of_le_of_ne (abs_nonneg x) (Ne.symm h))]
    exact Real.mul_le_sin (abs_nonneg x) hx

private theorem coordinate_bound {a k q : ℝ} (hk : |a*k| ≤ Real.pi) :
    k^2 ≤ (Real.pi/2)^2 * (2 * (latticeMomentum a (k+q))^2 + 2*q^2) := by
  have hs := sinc_lower (a*k/2)
    (by simpa [abs_div] using (div_le_div_of_nonneg_right hk (by norm_num : (0:ℝ) ≤ 2)))
  have hs₀ : 0 < 2/Real.pi := by positivity
  have hl : (2/Real.pi)*|k| ≤ |latticeMomentum a k| := by
    rw [latticeMomentum, abs_mul, abs_of_nonneg (hs₀.le.trans hs), mul_comm (2/Real.pi)]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg k)
  have h := latticeMomentum_shift a k q
  have ht : |latticeMomentum a k| ≤ |latticeMomentum a (k+q)| + |q| := by
    calc
      _ = |latticeMomentum a (k+q) - (latticeMomentum a (k+q) - latticeMomentum a k)| := by
        rw [sub_sub_cancel]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_left h _)
  have hk' : |k| ≤ (Real.pi/2) * (|latticeMomentum a (k+q)|+|q|) := by
    have h' := (mul_le_mul_of_nonneg_left (hl.trans ht) (by positivity : 0 ≤ Real.pi/2))
    calc
      |k| = (Real.pi/2) * (2/Real.pi*|k|) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := h'
  have hk'' : |k|^2 ≤ ((Real.pi/2) * (|latticeMomentum a (k+q)|+|q|))^2 := by gcongr
  rw [sq_abs, mul_pow] at hk''
  refine hk''.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  nlinarith [sq_abs (latticeMomentum a (k+q)), sq_abs q,
    sq_nonneg (|latticeMomentum a (k+q)| - |q|)]

/-- A spacing-independent envelope constant for a single shifted line. -/
def lineConstant (m : ℝ) (q : D → ℝ) : ℝ :=
  2*(Real.pi/2)^2 + (1 + 2*(Real.pi/2)^2*‖q‖^2)/m^2

/-- The shift need not stay in the first Brillouin zone. -/
theorem shifted_line_bound {m a : ℝ} (hm : 0 < m) (q k : D → ℝ)
    (hk : k ∈ box a) : flatLine m a (k+q) ≤ lineConstant m q * (1 + ‖k‖^2)⁻¹ := by
  let S := ∑ j, (latticeMomentum a (k j+q j))^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hden : 0 < m^2 + S := by positivity
  have hi : ∀ j, (k j)^2 ≤ 2*(Real.pi/2)^2*S + 2*(Real.pi/2)^2*‖q‖^2 := by
    intro j
    refine (coordinate_bound (q := q j) (hk j)).trans ?_
    have hs : (latticeMomentum a (k j+q j))^2 ≤ S :=
      Finset.single_le_sum (fun i _ => sq_nonneg (latticeMomentum a (k i+q i))) (Finset.mem_univ j)
    have hq : |q j| ≤ ‖q‖ := by
      simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg q)).1 le_rfl j
    have hq' : (q j)^2 ≤ ‖q‖^2 := by
      rw [← sq_abs (q j)]
      gcongr
    calc
      _ ≤ (Real.pi/2)^2 * (2*S+2*‖q‖^2) := by gcongr
      _ = _ := by ring
  let B := 2*(Real.pi/2)^2*S + 2*(Real.pi/2)^2*‖q‖^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn : ‖k‖ ≤ Real.sqrt B := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)).2 fun j => ?_
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hB]
    exact hi j
  have hn' : ‖k‖^2 ≤ B := by
    rw [← Real.sq_sqrt hB]
    gcongr
  change (m^2+S)⁻¹ ≤ lineConstant m q * (1+‖k‖^2)⁻¹
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hden (by positivity)]
  have hc : 0 ≤ (1+2*(Real.pi/2)^2*‖q‖^2)/m^2 := by positivity
  calc
    _ ≤ 1 + B := by linarith
    _ ≤ lineConstant m q * (m^2+S) := by
      unfold lineConstant
      dsimp [B]
      have hmul : (1+2*(Real.pi/2)^2*‖q‖^2)/m^2 * m^2 = 1+2*(Real.pi/2)^2*‖q‖^2 :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg hc hS, mul_nonneg (sq_nonneg (Real.pi/2)) (sq_nonneg m)]

/-- The one-loop lattice integrand formed from independently shifted lines. -/
def weights (m : I → ℝ) (q : I → D → ℝ) (a : ℝ) (k : D → ℝ) : ℝ :=
  ∏ i, flatLine (m i) a (k+q i)

/-- The same radial envelope controls every lattice spacing and the flat limit. -/
def envelope (m : I → ℝ) (q : I → D → ℝ) (k : D → ℝ) : ℝ :=
  (∏ i, lineConstant (m i) (q i)) * ((1+‖k‖^2)⁻¹)^Fintype.card I

theorem bound_on_box (m : I → ℝ) (q : I → D → ℝ) (hm : ∀ i, 0 < m i)
    (a : ℝ) (k : D → ℝ) :
    ‖(box a).indicator (weights m q a) k‖ ≤ envelope m q k := by
  classical
  by_cases hk : k ∈ box a
  · rw [Set.indicator_of_mem hk, Real.norm_eq_abs]
    unfold weights
    rw [abs_of_nonneg
        (Finset.prod_nonneg (fun i _ => (flatLine_pos (hm i) a _).le))]
    unfold envelope
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => (flatLine_pos (hm i) a _).le)
      (fun i _ => shifted_line_bound (hm i) (q i) k hk)
  · rw [Set.indicator_of_notMem hk, norm_zero]
    unfold envelope lineConstant
    positivity

theorem envelope_integrable (m : I → ℝ) (q : I → D → ℝ)
    (h : Fintype.card D < 2 * Fintype.card I) : Integrable (envelope m q) := by
  have h' : (Module.finrank ℝ (D → ℝ) : ℝ) < 2 * (Fintype.card I : ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact_mod_cast h
  have hi : Integrable (fun k : D → ℝ => (1+‖k‖^2)^(-(2*(Fintype.card I : ℝ))/2)) :=
    integrable_rpow_neg_one_add_norm_sq h'
  have he (k : D → ℝ) :
      (1+‖k‖^2)^(-(2*(Fintype.card I : ℝ))/2) = ((1+‖k‖^2)⁻¹)^Fintype.card I := by
    rw [show -(2*(Fintype.card I : ℝ))/2 = -(Fintype.card I : ℝ) by ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  simpa only [envelope, he] using hi.const_mul (∏ i, lineConstant (m i) (q i))

theorem weights_continuous (m : I → ℝ) (q : I → D → ℝ) (hm : ∀ i, 0 < m i) :
    Continuous (fun x : ℝ × (D → ℝ) => weights m q x.1 x.2) := by
  apply continuous_finset_prod
  intro i _
  exact (continuous_flatLine (hm i)).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))

theorem weights_integrable (m : I → ℝ) (q : I → D → ℝ) (hm : ∀ i, 0 < m i)
    (h : Fintype.card D < 2 * Fintype.card I) (a : ℝ) :
    Integrable ((box a).indicator (weights m q a)) := by
  apply (envelope_integrable m q h).mono'
  · exact (((weights_continuous m q hm).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable).indicator (measurable_box a)
  · exact ae_of_all _ (bound_on_box m q hm a)

/-- The continuum ordinary-propagator polygon is absolutely integrable
whenever twice the number of lines exceeds the momentum dimension. -/
theorem continuum_integrable (m : I → ℝ) (q : I → D → ℝ) (hm : ∀ i, 0 < m i)
    (h : Fintype.card D < 2 * Fintype.card I) :
    Integrable (fun k : D → ℝ => ∏ i, ((m i)^2+∑ j, (k j+q i j)^2)⁻¹) := by
  classical
  have hz : box (C := D) 0 = Set.univ := by ext k; simp [box, Real.pi_pos.le]
  have hi := weights_integrable m q hm h 0
  rw [hz, Set.indicator_univ] at hi
  change Integrable (fun k => weights m q 0 k) at hi
  simpa only [weights, flatLine_zero, Pi.add_apply] using hi

/-- One full Brillouin-zone integral converges to the absolutely convergent
continuum scalar polygon. A fixed Fourier-measure factor may be applied to both sides. -/
theorem remove_spacing (m : I → ℝ) (q : I → D → ℝ) (hm : ∀ i, 0 < m i)
    (h : Fintype.card D < 2 * Fintype.card I) :
    Tendsto (fun a => ∫ k in box a, weights m q a k) (𝓝 (0:ℝ))
      (𝓝 (∫ k : D → ℝ, ∏ i, ((m i)^2+∑ j, (k j+q i j)^2)⁻¹)) := by
  have hcont := weights_continuous m q hm
  simp_rw [← flatLine_zero, ← Pi.add_apply]
  change Tendsto _ _ (𝓝 (∫ k, weights m q 0 k))
  simp_rw [← integral_indicator (measurable_box _)]
  apply tendsto_integral_filter_of_dominated_convergence (envelope m q)
  · exact .of_forall (fun a => (weights_integrable m q hm h a).aestronglyMeasurable)
  · exact .of_forall (fun a => ae_of_all _ (bound_on_box m q hm a))
  · exact envelope_integrable m q h
  · apply ae_of_all
    intro k
    have hc := (hcont.comp (continuous_id.prodMk (continuous_const (y := k)))).continuousAt.tendsto (x := 0)
    apply hc.congr'
    filter_upwards [eventually_in_box k] with a ha
    simp [Set.indicator_of_mem ha]

end
end MarkovScattering.GraphMomentum.Polygon
