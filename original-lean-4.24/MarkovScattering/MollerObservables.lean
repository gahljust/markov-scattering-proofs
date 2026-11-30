import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The algebra of the three numbers read from the three-state chain at rates `-t`, `-u`:
the return odds `R = (y₁+y₂)(1/y₁+1/y₂)` and the word ratio `r = y₁/y₂`. For real
`s, t, u` with `s + t + u = 0` and `t, u < 0` this file proves `R = s²/(t u) = r + 2 + 1/r ≥ 4`,
the angle forms, the spin-sum identity, the equivalences of the exchange sign, and the
corresponding identity for the crossed (Bhabha) channel. -/

namespace MarkovScattering.MollerObservables

/-- Return odds of the chain at rates `y₁`, `y₂`. -/
noncomputable def returnOdds (y₁ y₂ : ℝ) : ℝ := (y₁ + y₂) * (1 / y₁ + 1 / y₂)

/-- Word ratio of the chain at rates `y₁`, `y₂`. -/
noncomputable def wordRatio (y₁ y₂ : ℝ) : ℝ := y₁ / y₂

section Theorem2a

variable {s t u : ℝ}

/-- Theorem 2(a): with rates `-t`, `-u`, `R = s²/(t u)`. -/
theorem returnOdds_eq (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    returnOdds (-t) (-u) = s ^ 2 / (t * u) := by
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  have : s = -(t + u) := by linarith
  subst this
  unfold returnOdds
  field_simp
  ring

/-- Theorem 2(a): `r = t/u`. -/
theorem wordRatio_eq : wordRatio (-t) (-u) = t / u := by
  unfold wordRatio
  rw [neg_div_neg_eq]

/-- Theorem 2(a): `R = r + 2 + 1/r` with `r = t/u > 0`. -/
theorem returnOdds_eq_ratio (ht : t < 0) (hu : u < 0) :
    returnOdds (-t) (-u) = wordRatio (-t) (-u) + 2 + 1 / wordRatio (-t) (-u) := by
  rw [wordRatio_eq]
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  unfold returnOdds
  field_simp
  ring

theorem wordRatio_pos (ht : t < 0) (hu : u < 0) : 0 < wordRatio (-t) (-u) := by
  rw [wordRatio_eq]; exact div_pos_of_neg_of_neg ht hu

/-- Theorem 2(a): `R ≥ 4`. -/
theorem four_le_returnOdds (ht : t < 0) (hu : u < 0) : 4 ≤ returnOdds (-t) (-u) := by
  unfold returnOdds
  have h1 : 0 < -t := by linarith
  have h2 : 0 < -u := by linarith
  rw [← sub_nonneg]
  have : (-t + -u) * (1 / -t + 1 / -u) - 4 = (t - u) ^ 2 / (t * u) := by
    have ht' : t ≠ 0 := ht.ne
    have hu' : u ≠ 0 := hu.ne
    field_simp; ring
  rw [this]
  exact div_nonneg (sq_nonneg _) (mul_pos_of_neg_of_neg ht hu).le

/-- Theorem 2(a): equality `R = 4` holds exactly when `t = u`. -/
theorem returnOdds_eq_four_iff (ht : t < 0) (hu : u < 0) :
    returnOdds (-t) (-u) = 4 ↔ t = u := by
  unfold returnOdds
  have h : (-t + -u) * (1 / -t + 1 / -u) - 4 = (t - u) ^ 2 / (t * u) := by
    have ht' : t ≠ 0 := ht.ne
    have hu' : u ≠ 0 := hu.ne
    field_simp; ring
  have hp : t * u ≠ 0 := (mul_pos_of_neg_of_neg ht hu).ne'
  constructor
  · intro h4
    rw [h4, sub_self, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 h
      linarith
    · exact absurd h hp
  · rintro rfl
    have : (-t + -t) * (1 / -t + 1 / -t) - 4 = 0 := by rw [h]; simp
    linarith

end Theorem2a

section Angle

/-- `t = -(s/2)(1 - cos θ)` (Theorem 2). -/
noncomputable def tAngle (s θ : ℝ) : ℝ := -(s / 2) * (1 - Real.cos θ)
/-- `u = -(s/2)(1 + cos θ)` (Theorem 2). -/
noncomputable def uAngle (s θ : ℝ) : ℝ := -(s / 2) * (1 + Real.cos θ)

variable {s θ : ℝ}

theorem angle_sum : s + tAngle s θ + uAngle s θ = 0 := by
  unfold tAngle uAngle; ring

theorem tAngle_neg (hs : 0 < s) (h0 : 0 < θ) (hπ : θ < Real.pi) : tAngle s θ < 0 := by
  have hc : Real.cos θ < 1 := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  unfold tAngle
  nlinarith

theorem uAngle_neg (hs : 0 < s) (h0 : 0 < θ) (hπ : θ < Real.pi) : uAngle s θ < 0 := by
  have hc : -1 < Real.cos θ := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.neg_one_le_cos θ]
  unfold uAngle
  nlinarith

/-- Theorem 2(a): `r = tan²(θ/2)`. -/
theorem wordRatio_angle (hs : 0 < s) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    wordRatio (-tAngle s θ) (-uAngle s θ) = Real.tan (θ / 2) ^ 2 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [wordRatio_eq]
  have hc : Real.cos (θ / 2) ^ 2 ≠ 0 := by
    have : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    positivity
  have hu := uAngle_neg hs h0 hπ
  have e : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
  unfold tAngle uAngle at hu ⊢
  rw [e] at hu ⊢
  rw [div_eq_div_iff hu.ne hc]
  ring

/-- Theorem 2(a): `R = 4 / sin² θ`. -/
theorem returnOdds_angle (hs : 0 < s) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    returnOdds (-tAngle s θ) (-uAngle s θ) = 4 / Real.sin θ ^ 2 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [returnOdds_eq angle_sum (tAngle_neg hs h0 hπ) (uAngle_neg hs h0 hπ)]
  have := Real.sin_sq_add_cos_sq θ
  unfold tAngle uAngle
  have hs' : s ≠ 0 := hs.ne'
  have hsq : Real.sin θ ^ 2 ≠ 0 := by positivity
  have h1 : (-(s / 2) * (1 - Real.cos θ)) * (-(s / 2) * (1 + Real.cos θ))
      = s ^ 2 / 4 * Real.sin θ ^ 2 := by nlinarith
  rw [h1]
  field_simp

/-- Theorem 2(a): `R - 1 = (3 + cos² θ)/sin² θ`. -/
theorem returnOdds_sub_one_angle (hs : 0 < s) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    returnOdds (-tAngle s θ) (-uAngle s θ) - 1 = (3 + Real.cos θ ^ 2) / Real.sin θ ^ 2 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [returnOdds_angle hs h0 hπ]
  have hsq : Real.sin θ ^ 2 ≠ 0 := by positivity
  have := Real.sin_sq_add_cos_sq θ
  field_simp
  linarith

end Angle

section SpinSum

variable {s t u : ℝ}

/-- Theorem 2(c): `R² + r² + (1/r)² = 2 (R-1)² = (s²+u²)/t² + (s²+t²)/u² + 2s²/(t u)`. -/
theorem spin_sum (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    returnOdds (-t) (-u) ^ 2 + wordRatio (-t) (-u) ^ 2 + (1 / wordRatio (-t) (-u)) ^ 2
        = 2 * (returnOdds (-t) (-u) - 1) ^ 2 ∧
    2 * (returnOdds (-t) (-u) - 1) ^ 2
        = (s ^ 2 + u ^ 2) / t ^ 2 + (s ^ 2 + t ^ 2) / u ^ 2 + 2 * s ^ 2 / (t * u) := by
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  have hs' : s = -(t + u) := by linarith
  rw [returnOdds_eq hs ht hu, wordRatio_eq]
  subst hs'
  constructor <;> (field_simp; ring)

end SpinSum

section ExchangeSign

variable {s t u ρ : ℝ}

/-- The amplitude `M η = ρ (1/t - η/u)`. -/
noncomputable def amp (ρ η t u : ℝ) : ℝ := ρ * (1 / t - η / u)

/-- The amplitude with the two legs exchanged: `(ρ, t) ↔ (ρ₂, u)` with `ρ₂ = -ρ`. -/
noncomputable def ampSwap (ρ η t u : ℝ) : ℝ := -ρ / u + η * ρ / t

/-- Theorem 4: `M(3↔4) = η M` for `η² = 1`. -/
theorem ampSwap_eq {η : ℝ} (hη : η ^ 2 = 1) (ht : t ≠ 0) (hu : u ≠ 0) :
    ampSwap ρ η t u = η * amp ρ η t u := by
  unfold ampSwap amp
  have : η * η = 1 := by nlinarith
  field_simp
  linear_combination (ρ * t) * hη

/-- The reduced amplitude `f η (t, u) = 2 (1/t - η/u)`. -/
noncomputable def redAmp (η t u : ℝ) : ℝ := 2 * (1 / t - η / u)

private theorem amp_ne_zero {η : ℝ} (hη : η = 1 ∨ η = -1) (hρ : ρ ≠ 0) (ht : t < 0) (hu : u < 0)
    (htu : t ≠ u) : amp ρ η t u ≠ 0 := by
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  unfold amp
  refine mul_ne_zero hρ ?_
  rcases hη with rfl | rfl
  · intro h
    apply htu
    field_simp at h
    linarith
  · have : 1 / t + 1 / u < 0 := by
      have := one_div_neg.2 ht
      have := one_div_neg.2 hu
      linarith
    intro h
    simp only [neg_div] at h
    linarith [show 1 / t - -(1 / u) = 1 / t + 1 / u by ring]

/-- Theorem 4 (i) ⇔ (ii): `M η` is odd under the exchange `3 ↔ 4` exactly when `η = -1`. -/
theorem sign_iff_odd {η : ℝ} (hη : η = 1 ∨ η = -1) (hρ : ρ ≠ 0) (ht : t < 0) (hu : u < 0)
    (htu : t ≠ u) : η = -1 ↔ ampSwap ρ η t u = -amp ρ η t u := by
  have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hne := amp_ne_zero hη hρ ht hu htu
  rw [ampSwap_eq hη2 ht.ne hu.ne]
  constructor
  · rintro rfl; ring
  · intro h
    have : (η + 1) * amp ρ η t u = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hne

/-- Theorem 4 (i) ⇔ (iii): `M η = -ρ R / s`, the return odds at rates `-t`, `-u` times the factor
`-ρ/s`, exactly when `η = -1`. -/
theorem sign_iff_returnOdds {η : ℝ} (hη : η = 1 ∨ η = -1) (hρ : ρ ≠ 0) (hs : s + t + u = 0)
    (ht : t < 0) (hu : u < 0) :
    η = -1 ↔ amp ρ η t u = -ρ * returnOdds (-t) (-u) / s := by
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  have hs' : s = -(t + u) := by linarith
  have hs0 : s ≠ 0 := by rw [hs']; linarith
  rw [returnOdds_eq hs ht hu]
  unfold amp
  have key : -ρ * (s ^ 2 / (t * u)) / s = ρ * (1 / t + 1 / u) := by
    rw [hs']; field_simp; ring
  rw [key]
  constructor
  · rintro rfl; ring
  · intro h
    have h2 : ρ * ((1 / u) * (η + 1)) = 0 := by linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hρ
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by simpa using hu')
      · linarith

/-- Theorem 4 (i) ⇔ (iv): the reduced amplitude `2 (1/t - η/u)` is symmetric under `t ↔ u`
exactly when `η = -1`. -/
theorem sign_iff_symmetric {η : ℝ} (ht : t < 0) (hu : u < 0) (htu : t ≠ u) :
    η = -1 ↔ redAmp η u t = redAmp η t u := by
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  unfold redAmp
  have : 2 * (1 / u - η / t) - 2 * (1 / t - η / u) = 2 * (1 + η) * (1 / u - 1 / t) := by ring
  have hd : 1 / u - 1 / t ≠ 0 := by
    intro h; apply htu; field_simp at h; linarith
  constructor
  · rintro rfl; ring
  · intro h
    have h0 : 2 * (1 + η) * (1 / u - 1 / t) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd h hd

/-- Theorem 4, the case `η = +1`: `M₊ = -ρ (τ₊ - τ₋)/s` with `τ₊ - τ₋ = s (1/y₁ - 1/y₂)`,
`y₁ = -t`, `y₂ = -u`. -/
theorem amp_plus_eq (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    amp ρ 1 t u = -ρ * (s * (1 / (-t) - 1 / (-u))) / s := by
  have hs0 : s ≠ 0 := by
    have : s = -(t + u) := by linarith
    rw [this]; linarith
  unfold amp
  field_simp
  ring

/-- Theorem 4, `η = +1`: the amplitude vanishes at `t = u`. -/
theorem amp_plus_self (ρ t : ℝ) : amp ρ 1 t t = 0 := by
  unfold amp; ring

/-- Theorem 4, `η = +1`: `M₊` differs from `-ρ R / s` by `2ρ / y₂ = 2ρ/(-u)`. -/
theorem amp_plus_sub (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    amp ρ 1 t u - (-ρ * returnOdds (-t) (-u) / s) = 2 * ρ / (-u) := by
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  have hs' : s = -(t + u) := by linarith
  have hs0 : s ≠ 0 := by rw [hs']; linarith
  rw [returnOdds_eq hs ht hu]
  unfold amp
  rw [hs']
  have : t + u ≠ 0 := by linarith
  field_simp
  ring

end ExchangeSign

section Bhabha

variable {s t u : ℝ}

/-- Proposition 7(c): `R_B = u²/(s t) = r_B + 2 + 1/r_B` with `r_B = s/t`, when `s + t + u = 0`. -/
theorem bhabha_identity (hs : s + t + u = 0) (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    u ^ 2 / (s * t) = s / t + 2 + 1 / (s / t) := by
  have : u = -(s + t) := by linarith
  subst this
  field_simp
  ring

/-- Proposition 7(c): in the physical region `s > 0 > t`, `u < 0`, both `r_B` and `R_B` are negative. -/
theorem bhabha_neg (hs : 0 < s) (ht : t < 0) (hu : u < 0) :
    s / t < 0 ∧ u ^ 2 / (s * t) < 0 := by
  refine ⟨div_neg_of_pos_of_neg hs ht, div_neg_of_pos_of_neg (by nlinarith [mul_pos_of_neg_of_neg hu hu]) ?_⟩
  exact mul_neg_of_pos_of_neg hs ht

end Bhabha

end MarkovScattering.MollerObservables
