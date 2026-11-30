import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The beam-normal asymmetry of electron-electron scattering at any mass

At leading order in the fine-structure constant, the beam-normal single-spin asymmetry of
electron-electron scattering in the centre-of-mass frame is, in units of alpha, a closed
form in `κ = m²/p²` and the scattering angle `θ`.  This file defines that closed form, the
high-energy function `h(θ)`, and proves:

* the closed form with its prefactor `m/p` removed, at `κ = 0`, equals `h(θ) / 2`;
* the closed form and `h` are odd under `θ ↦ π - θ`, and vanish at `θ = π/2`;
* the denominator `W` is positive for `κ ≥ 0` and `0 < θ < π`;
* the ratio of the closed form to its high-energy form `(m/√s) h(θ)` tends to `1` as
  `κ → 0⁺` at a fixed angle where `h(θ) ≠ 0`.

The closed form is quoted from the source note, not derived here.  The derivation by angular
integration is outside this file.
-/

namespace MarkovScattering.BeamNormalAsymmetry

open Real Filter Topology

/-- `a = (1 - cos θ)/2 = sin²(θ/2)`. -/
noncomputable def aa (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2

/-- `d = (1 + cos θ)/2 = cos²(θ/2)`. -/
noncomputable def dd (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2

/-- The return odds `R = 4 / sin² θ` of the chain at rates `-t`, `-u`. -/
noncomputable def retOdds (θ : ℝ) : ℝ := 4 / Real.sin θ ^ 2

/-- The denominator `W = [(2+κ)² R (R-3) + 4 (1+R)] / 4` (quoted from the note, equation (6)). -/
noncomputable def W (κ θ : ℝ) : ℝ :=
  ((2 + κ) ^ 2 * retOdds θ * (retOdds θ - 3) + 4 * (1 + retOdds θ)) / 4

/-- The numerator `3a(2+2d+κ) ln a - 3d(2+2a+κ) ln d - c sn²` of equation (6). -/
noncomputable def numer (κ θ : ℝ) : ℝ :=
  3 * aa θ * (2 + 2 * dd θ + κ) * Real.log (aa θ)
    - 3 * dd θ * (2 + 2 * aa θ + κ) * Real.log (dd θ) - Real.cos θ * Real.sin θ ^ 2

/-- The closed form of equation (6) with its prefactor `m/p = √κ` removed. -/
noncomputable def G (κ θ : ℝ) : ℝ := numer κ θ / (Real.sin θ ^ 3 * W κ θ)

/-- The beam-normal asymmetry in units of alpha at any mass, equation (6):
`A_n/α = √κ · G`. -/
noncomputable def asym (κ θ : ℝ) : ℝ := Real.sqrt κ * G κ θ

/-- The high-energy function `h(θ)`: the massless numerator written as
`3(3-c²) ln tan²(θ/2) - 6c ln(sn²/4) - 2c sn²`, times `sn/(3+c²)²`. -/
noncomputable def h (θ : ℝ) : ℝ :=
  (3 * (3 - Real.cos θ ^ 2) * Real.log (Real.tan (θ / 2) ^ 2)
      - 6 * Real.cos θ * Real.log (Real.sin θ ^ 2 / 4) - 2 * Real.cos θ * Real.sin θ ^ 2)
    * Real.sin θ / (3 + Real.cos θ ^ 2) ^ 2

/-- The high-energy form `(m/√s) h(θ)` of the asymmetry in units of alpha, in terms of `κ`:
`m/√s = √κ / (2 √(1+κ))`. -/
noncomputable def highEnergy (κ θ : ℝ) : ℝ := Real.sqrt κ / (2 * Real.sqrt (1 + κ)) * h θ

lemma sin_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 hπ

lemma aa_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < aa θ := by
  have : Real.cos θ < 1 := by
    have := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  unfold aa; linarith

lemma dd_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < dd θ := by
  have : -1 < Real.cos θ := by
    have := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.neg_one_le_cos θ]
  unfold dd; linarith

/-- Statement 4: the denominator `W` is positive for `κ ≥ 0` and `0 < θ < π`. -/
theorem W_pos {κ θ : ℝ} (hκ : 0 ≤ κ) (h0 : 0 < θ) (hπ : θ < π) : 0 < W κ θ := by
  have hs := sin_pos h0 hπ
  have hs1 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  have hR : 4 ≤ retOdds θ := by
    unfold retOdds
    rw [le_div_iff₀ (by positivity)]; nlinarith
  unfold W
  have : 0 < (2 + κ) ^ 2 * retOdds θ * (retOdds θ - 3) := by
    have : 0 < retOdds θ * (retOdds θ - 3) := by nlinarith
    have h2 : 0 < (2 + κ) ^ 2 := by positivity
    nlinarith
  linarith

/-- Reflection `θ ↦ π - θ` exchanges `a` and `d`. -/
lemma aa_pi_sub (θ : ℝ) : aa (π - θ) = dd θ := by
  unfold aa dd; rw [Real.cos_pi_sub]; ring

lemma dd_pi_sub (θ : ℝ) : dd (π - θ) = aa θ := by
  unfold aa dd; rw [Real.cos_pi_sub]; ring

/-- Statement 2 (any mass): the numerator is odd under `θ ↦ π - θ`. -/
theorem numer_pi_sub (κ θ : ℝ) : numer κ (π - θ) = - numer κ θ := by
  unfold numer
  rw [aa_pi_sub, dd_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub]; ring

lemma W_pi_sub (κ θ : ℝ) : W κ (π - θ) = W κ θ := by
  unfold W retOdds; rw [Real.sin_pi_sub]

/-- Statement 2 (any mass): `G(κ, π - θ) = -G(κ, θ)`. -/
theorem G_pi_sub (κ θ : ℝ) : G κ (π - θ) = - G κ θ := by
  unfold G
  rw [numer_pi_sub, W_pi_sub, Real.sin_pi_sub]; ring

/-- Statement 2 (any mass): the asymmetry is odd about 90 degrees at every `κ`. -/
theorem asym_pi_sub (κ θ : ℝ) : asym κ (π - θ) = - asym κ θ := by
  unfold asym; rw [G_pi_sub]; ring

/-- Statement 3: the numerator vanishes at `θ = π/2`. -/
theorem numer_pi_div_two (κ : ℝ) : numer κ (π / 2) = 0 := by
  unfold numer aa dd
  rw [Real.cos_pi_div_two]; norm_num

/-- Statement 3 (any mass): the closed form vanishes at 90 degrees. -/
theorem asym_pi_div_two (κ : ℝ) : asym κ (π / 2) = 0 := by
  unfold asym G; rw [numer_pi_div_two]; simp

/-- Statement 2: `h(π - θ) = -h(θ)`. -/
theorem h_pi_sub (θ : ℝ) : h (π - θ) = - h θ := by
  have ht : Real.tan ((π - θ) / 2) = 1 / Real.tan (θ / 2) := by
    have : (π - θ) / 2 = π / 2 - θ / 2 := by ring
    rw [this, Real.tan_pi_div_two_sub]; simp [Real.tan_eq_sin_div_cos]
  unfold h
  rw [ht, Real.cos_pi_sub, Real.sin_pi_sub]
  have : Real.log ((1 / Real.tan (θ / 2)) ^ 2) = - Real.log (Real.tan (θ / 2) ^ 2) := by
    rw [one_div, inv_pow, Real.log_inv]
  rw [this]; ring_nf

/-- Statement 3: `h(π/2) = 0`. -/
theorem h_pi_div_two : h (π / 2) = 0 := by
  unfold h
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have h1 : Real.tan (π / 2 / 2) = 1 := by
    have : π / 2 / 2 = π / 4 := by ring
    rw [this, Real.tan_pi_div_four]
  rw [h1]; simp

/-- The identity `tan²(θ/2) = a/d`. -/
lemma tan_sq_half {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : Real.tan (θ / 2) ^ 2 = aa θ / dd θ := by
  have hd := dd_pos h0 hπ
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hcos : Real.cos (θ / 2) ^ 2 = dd θ := by unfold dd; rw [hc]; ring
  have hsin : Real.sin (θ / 2) ^ 2 = aa θ := by
    unfold aa; rw [hc]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [Real.tan_eq_sin_div_cos, div_pow, hsin, hcos]

/-- Statement 1: at `κ = 0` the closed form with its prefactor removed is `h(θ)/2`. -/
theorem G_zero {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : G 0 θ = h θ / 2 := by
  have hs := sin_pos h0 hπ
  have ha := aa_pos h0 hπ
  have hd := dd_pos h0 hπ
  have hs2 : Real.sin θ ^ 2 = 4 * aa θ * dd θ := by
    unfold aa dd; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsum : aa θ + dd θ = 1 := by unfold aa dd; ring
  have hc : Real.cos θ = dd θ - aa θ := by unfold aa dd; ring
  have hl1 : Real.log (Real.tan (θ / 2) ^ 2) = Real.log (aa θ) - Real.log (dd θ) := by
    rw [tan_sq_half h0 hπ, Real.log_div ha.ne' hd.ne']
  have hl2 : Real.log (Real.sin θ ^ 2 / 4) = Real.log (aa θ) + Real.log (dd θ) := by
    rw [hs2]
    have : 4 * aa θ * dd θ / 4 = aa θ * dd θ := by ring
    rw [this, Real.log_mul ha.ne' hd.ne']
  have hR : retOdds θ = 1 / (aa θ * dd θ) := by
    unfold retOdds; rw [hs2]; field_simp
  have hW : W 0 θ = (retOdds θ - 1) ^ 2 := by unfold W; ring
  have hR1 : retOdds θ - 1 = (3 + Real.cos θ ^ 2) / Real.sin θ ^ 2 := by
    unfold retOdds; field_simp; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hden : 0 < 3 + Real.cos θ ^ 2 := by positivity
  unfold G h numer
  rw [hW, hR1, hl1, hl2]
  have hsne := hs.ne'
  field_simp
  rw [hc, hs2]
  have : aa θ = 1 - dd θ := by linarith
  rw [this]
  ring

lemma G_continuous {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : ContinuousAt (fun κ => G κ θ) 0 := by
  have hs := sin_pos h0 hπ
  have hW : W 0 θ ≠ 0 := (W_pos le_rfl h0 hπ).ne'
  unfold G numer W
  have hW' : (fun κ : ℝ => ((2 + κ) ^ 2 * retOdds θ * (retOdds θ - 3) + 4 * (1 + retOdds θ)) / 4) 0
      ≠ 0 := hW
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  have : Real.sin θ ^ 3 ≠ 0 := by positivity
  simpa [W] using mul_ne_zero this hW

/-- Statement 5: at a fixed angle with `h(θ) ≠ 0`, the ratio of the closed form to the
high-energy form `(m/√s) h(θ)` tends to `1` as `κ → 0⁺`. -/
theorem asym_div_highEnergy_tendsto {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) (hh : h θ ≠ 0) :
    Tendsto (fun κ => asym κ θ / highEnergy κ θ) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun κ : ℝ => 2 * Real.sqrt (1 + κ) * G κ θ / h θ) 0 := by
    refine ContinuousAt.div_const (ContinuousAt.mul ?_ (G_continuous h0 hπ)) _
    exact (by fun_prop : Continuous fun κ : ℝ => 2 * Real.sqrt (1 + κ)).continuousAt
  have hlim : Tendsto (fun κ : ℝ => 2 * Real.sqrt (1 + κ) * G κ θ / h θ) (𝓝[>] 0) (𝓝 1) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have e : 2 * Real.sqrt (1 + 0) * G 0 θ / h θ = 1 := by
      rw [G_zero h0 hπ]; simp; field_simp
    rwa [e] at this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ' : 0 < κ := hκ
  have h1 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ'
  have h2 : 0 < Real.sqrt (1 + κ) := Real.sqrt_pos.mpr (by linarith)
  unfold asym highEnergy
  field_simp
