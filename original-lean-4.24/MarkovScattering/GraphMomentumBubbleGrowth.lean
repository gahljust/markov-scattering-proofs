import MarkovScattering.GraphMomentumBubbleDivergence
import MarkovScattering.GraphMomentumPolygon4Cycle

namespace MarkovScattering.GraphMomentum.Polygon
noncomputable section
open MeasureTheory Filter Topology Set Lattice

local notation "P" => Fin 4 → ℝ

private theorem geometric_lower {m : ℝ} (hm : 0 < m) (a : ℝ) (k : P) :
    flatLine m 0 k ≤ flatLine m a k := by
  rw [flatLine_zero]
  unfold flatLine
  apply inv_anti₀ (by positivity)
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j _
  rw [mul_pow]
  have h := Real.abs_sinc_le_one (a*k j/2)
  have hs : |Real.sinc (a*k j/2)|^2 ≤ 1^2 := by gcongr
  rw [sq_abs, one_pow] at hs
  nlinarith [mul_nonneg (sq_nonneg (k j)) (sub_nonneg.mpr hs)]

private theorem monotone_lower {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i)
    (q : Fin 2 → P) (a : ℝ) (k : P) : weights m q 0 k ≤ weights m q a k :=
  Finset.prod_le_prod (fun i _ => (flatLine_pos (hm i) 0 _).le)
    (fun i _ => geometric_lower (hm i) a _)

private theorem cutoff_unbounded (f : P → ℝ) (hf : Continuous f) (hp : ∀ k, 0 ≤ f k)
    (hn : ¬Integrable f) (B : ℝ) :
    ∃ n : ℕ, B < ∫ k in Metric.closedBall (0 : P) n, f k := by
  by_contra! hc
  let S (n : ℕ) := Metric.closedBall (0 : P) n
  have hS : (⋃ n, S n) = univ := by
    ext k
    simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true, S]
    exact exists_nat_ge _
  have hM : Monotone S := fun i j hij => Metric.closedBall_subset_closedBall (by exact_mod_cast hij)
  apply hn
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).2 ?_⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure P)), ← hS,
      setLIntegral_iUnion_of_directed _ (fun i j => ⟨max i j, hM (le_max_left ..), hM (le_max_right ..)⟩)]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := B))
  have hi := hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : P) (n : ℝ)) (μ := volume)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact ENNReal.ofReal_le_ofReal (hc n)

private theorem local_compact {a : ℝ} (ha : 0 < a) : IsCompact (FlatLoops.box (C := Fin 4) a) := by
  have he : FlatLoops.box (C := Fin 4) a = Metric.closedBall (0 : P) (Real.pi/a) := by
    ext k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    change (∀ j, |a*k j| ≤ Real.pi) ↔ ∀ j, ‖k j‖ ≤ Real.pi/a
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos ha, le_div_iff₀ ha, mul_comm a]
  rw [he]
  exact isCompact_closedBall _ _

private theorem lower_box {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) (q : Fin 2 → P)
    (B : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), B < ∫ k in FlatLoops.box a, weights m q a k := by
  have hcont (a : ℝ) : Continuous (weights m q a) := by
    unfold weights
    apply continuous_finset_prod
    intro i _
    have h1 : Continuous (fun z : ℝ × P => flatLine (m i) z.1 z.2) :=
      continuous_flatLine (hm i)
    have h2 : Continuous (fun k : P => (a,k+q i)) := by fun_prop
    exact h1.comp h2
  have hp (a : ℝ) (k : P) : 0 ≤ weights m q a k :=
    Finset.prod_nonneg fun i _ => (flatLine_pos (hm i) a _).le
  have hn : ¬ Integrable (weights m q 0) := by
    have h := bubble4_not_integrable (hm 0) (hm 1) (q 0) (q 1)
    have he (k : P) : weights m q 0 k =
      (m 0^2 + ∑ j, (k j+q 0 j)^2)⁻¹ * (m 1^2 + ∑ j, (k j+q 1 j)^2)⁻¹ := by
      simp only [weights, Fin.prod_univ_two, flatLine_zero, Pi.add_apply]
    rw [funext he]
    exact h
  obtain ⟨n, hn⟩ := cutoff_unbounded _ (hcont 0) (hp 0) hn B
  have hs : ∀ᶠ a : ℝ in 𝓝 0, a * (n : ℝ) < Real.pi := by
    have hc : ContinuousAt (fun a : ℝ => a*(n:ℝ)) 0 := by fun_prop
    exact hc.tendsto.eventually_lt_const (by simpa using Real.pi_pos)
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha hapos
  change 0 < a at hapos
  have hsub : Metric.closedBall (0 : P) n ⊆ FlatLoops.box a := by
    intro k hk j
    rw [Metric.mem_closedBall, dist_zero_right] at hk
    have hj := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).1 hk j
    rw [Real.norm_eq_abs] at hj
    rw [abs_mul, abs_of_pos hapos]
    exact (mul_le_mul_of_nonneg_left hj hapos.le).trans ha.le
  have i0 := (hcont 0).continuousOn.integrableOn_compact (isCompact_closedBall (0 : P) n)
    (μ := volume)
  have i1 := (hcont a).continuousOn.integrableOn_compact (local_compact hapos) (μ := volume)
  exact hn.trans_le <| (integral_mono i0 (i1.mono_set hsub) (monotone_lower hm q a)).trans
    (setIntegral_mono_set i1 (ae_of_all _ (hp a)) hsub.eventuallyLE)

/-- The real part of the calibrated, unsubtracted four-dimensional two-line
cycle reading eventually exceeds any fixed threshold. The grid is refined at
each fixed sufficiently small positive spacing. -/
theorem bubble4_cycle_exceeds {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i)
    (q : Fin 2 → P) (B : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ n in atTop,
      B < (cycleCalibrated n ha hm q).re := by
  let c : ℝ := (1/(2*Real.pi))^Fintype.card (Fin 4)
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [lower_box hm q ((max B 0)/c)] with a h
  intro ha
  have hb : B < c * ∫ k in FlatLoops.box a, weights m q a k := by
    rw [div_lt_iff₀ hc] at h
    exact (le_max_left _ _).trans_lt (by simpa only [mul_comm] using h)
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (grid_to_box ha hm q)
  have hh := ht.eventually_const_lt hb
  simpa only [cycleCalibrated_eq] using hh

end
end MarkovScattering.GraphMomentum.Polygon
