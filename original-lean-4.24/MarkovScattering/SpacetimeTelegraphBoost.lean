import MarkovScattering.SpacetimeTelegraphLimit

/-!
# Telegraph generator and boost of the flip rates

The finite tilted velocity block, accelerated by the site count, converges
to the continuous-time tilted telegraph generator. Its positive eigenpair
gives the biased flip rates E-q and E+q by a Doob transform. A Lorentz boost
rescales these two rates reciprocally.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open Filter Topology

def telegraphTiltedGenerator (γ q : ℝ) (f : ℝ × ℝ) : ℝ × ℝ :=
  (γ * (f.2 - f.1) + q * f.1, γ * (f.1 - f.2) - q * f.2)

def persistentTiltedEuler (n : ℕ) (γ q : ℝ) (f : ℝ × ℝ) : ℝ × ℝ :=
  let z := persistentVelocityBlock (γ / (n : ℝ)) (q / (n : ℝ)) f
  ((n : ℝ) * (z.1 - f.1), (n : ℝ) * (z.2 - f.2))

/-- The limiting operator on the velocity bit comes from the actual finite
tilted kernel's invariant velocity subspace. -/
theorem persistentTiltedEuler_tendsto (γ q : ℝ) (f : ℝ × ℝ) :
    Tendsto (fun N => persistentTiltedEuler (N + 3) γ q f) atTop
      (𝓝 (telegraphTiltedGenerator γ q f)) := by
  let n (N : ℕ) : ℝ := ((N + 3 : ℕ) : ℝ)
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro N
    change (N : ℝ) ≤ ((N + 3 : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right N 3
  have hpos (N : ℕ) : 0 < n N := by dsimp [n]; positivity
  have hinv := tendsto_inv_atTop_zero.comp hn
  have hExp (r : ℝ) : Tendsto (fun N => Real.exp (r / n N)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := r)).mul hinv
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp h
  have hShift (r : ℝ) :
      Tendsto (fun N => n N * (Real.exp (r / n N) - 1)) atTop (𝓝 r) := by
    have h1 := cycleSites_mul_cosh_sub_one_tendsto hn hpos r
    have h2 := cycleSites_mul_sinh_tendsto hn hpos r
    have h := h1.add h2
    simp only [zero_add] at h
    apply h.congr
    intro N
    rw [← Real.cosh_add_sinh]
    ring
  have hStay (r : ℝ) :
      Tendsto (fun N => n N * (Real.exp (r / n N) - 1) - γ * Real.exp (r / n N))
        atTop (𝓝 (r - γ)) := by
    simpa only [mul_one] using (hShift r).sub ((tendsto_const_nhds (x := γ)).mul (hExp r))
  have hFlip (r : ℝ) : Tendsto (fun N => γ * Real.exp (r / n N)) atTop (𝓝 γ) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := γ)).mul (hExp r)
  have h1 := ((hStay q).mul (tendsto_const_nhds (x := f.1))).add
    ((hFlip (-q)).mul (tendsto_const_nhds (x := f.2)))
  have h2 := ((hFlip q).mul (tendsto_const_nhds (x := f.1))).add
    ((hStay (-q)).mul (tendsto_const_nhds (x := f.2)))
  have h := h1.prodMk_nhds h2
  have htarget : ((q - γ) * f.1 + γ * f.2, γ * f.1 + (-q - γ) * f.2) =
      telegraphTiltedGenerator γ q f := by
    unfold telegraphTiltedGenerator
    apply Prod.ext <;> ring
  rw [htarget] at h
  apply h.congr
  intro N
  have hdiv : n N * (γ / n N) = γ := by field_simp [(hpos N).ne']
  change (((n N * (Real.exp (q / n N) - 1) - γ * Real.exp (q / n N)) * f.1 +
      (γ * Real.exp ((-q) / n N)) * f.2),
      ((γ * Real.exp (q / n N)) * f.1 +
        (n N * (Real.exp ((-q) / n N) - 1) - γ * Real.exp ((-q) / n N)) * f.2)) = _
  rw [neg_div]
  change _ = ((n N) * (((1 - γ / n N) * Real.exp (q / n N) * f.1 +
        γ / n N * Real.exp (-(q / n N)) * f.2) - f.1),
      (n N) * ((γ / n N * Real.exp (q / n N) * f.1 +
        (1 - γ / n N) * Real.exp (-(q / n N)) * f.2) - f.2))
  conv_lhs => rw [← hdiv]
  apply Prod.ext <;> ring

def telegraphTiltEigenfunction (γ q E : ℝ) : ℝ × ℝ := (γ, E - q)

/-- The positive eigenfunction for the limiting tilted generator. -/
theorem telegraphTiltedGenerator_eigenpair {γ q E : ℝ} (hγ : 0 < γ) (hE : |q| < E)
    (hmass : E ^ 2 - q ^ 2 = γ ^ 2) :
    0 < (telegraphTiltEigenfunction γ q E).1 ∧ 0 < (telegraphTiltEigenfunction γ q E).2 ∧
      telegraphTiltedGenerator γ q (telegraphTiltEigenfunction γ q E) =
        ((E - γ) * γ, (E - γ) * (E - q)) := by
  refine ⟨hγ, sub_pos.mpr ((le_abs_self q).trans_lt hE), ?_⟩
  unfold telegraphTiltedGenerator telegraphTiltEigenfunction
  apply Prod.ext
  · ring
  · linear_combination -hmass

def telegraphDoobGenerator (γ q E : ℝ) (f : ℝ × ℝ) : ℝ × ℝ :=
  let h := telegraphTiltEigenfunction γ q E
  let L := telegraphTiltedGenerator γ q (h.1 * f.1, h.2 * f.2)
  (L.1 / h.1 - (E - γ) * f.1, L.2 / h.2 - (E - γ) * f.2)

theorem telegraphDoob_flip_rates {γ q E : ℝ} (hγ : 0 < γ) (hE : |q| < E)
    (hmass : E ^ 2 - q ^ 2 = γ ^ 2) (f : ℝ × ℝ) :
    telegraphDoobGenerator γ q E f =
      ((E - q) * (f.2 - f.1), (E + q) * (f.1 - f.2)) := by
  have hD : E - q ≠ 0 := (sub_pos.mpr ((le_abs_self q).trans_lt hE)).ne'
  unfold telegraphDoobGenerator telegraphTiltEigenfunction telegraphTiltedGenerator
  apply Prod.ext
  · dsimp only
    field_simp [hγ.ne']
    ring
  · dsimp only
    field_simp [hD]
    linear_combination -f.1 * hmass

/-- The invariant two-velocity occupation has mean signed velocity q/E. -/
theorem telegraphDoob_stationary_velocity {q E : ℝ} (hE : |q| < E) :
    let Pplus := (E + q) / (2 * E)
    let Pminus := (E - q) / (2 * E)
    0 < Pplus ∧ 0 < Pminus ∧ Pplus + Pminus = 1 ∧
      Pplus * (E - q) = Pminus * (E + q) ∧ Pplus - Pminus = q / E := by
  have hEpos := (abs_nonneg q).trans_lt hE
  have hp : 0 < E + q := by linarith only [hE, neg_le_abs q]
  have hm : 0 < E - q := (sub_pos.mpr ((le_abs_self q).trans_lt hE))
  refine ⟨div_pos hp (by positivity), div_pos hm (by positivity), ?_, ?_, ?_⟩
  all_goals field_simp [hEpos.ne'] <;> ring

/-- The positive and negative velocity flip rates rescale by opposite
rapidity factors under a Lorentz boost of the energy and momentum. -/
theorem telegraphBoost_flip_rates (s E q : ℝ) :
    let z := cycleBoost s (E, q)
    z.1 - z.2 = Real.exp (-s) * (E - q) ∧ z.1 + z.2 = Real.exp s * (E + q) := by
  dsimp only [cycleBoost]
  constructor
  · rw [← Real.cosh_sub_sinh]
    ring
  · rw [← Real.cosh_add_sinh]
    ring

end

end MarkovScattering.Spacetime
