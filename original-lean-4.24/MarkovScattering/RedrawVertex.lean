import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FunProp

/-! The vertex of the redraw chain for frame charge `n` and dwell number `J`: the g-factor
`g = -2/(n+2)` obtained from the monopole `G_E(0) = 1` and the dipole
`G_M(0) = -n/(n+2)`, the charge and magnetic radii `r_E^2`, `r_M^2` as quoted in closed form,
the dwell numbers at which the charge radius vanishes (`J^2 = 6 n + 19`), the Beta-mean
identity behind the Wigner-Eckart constant `2/(n+2)`, and the slow-agent coefficient
`-37/9` at `n = 1`, `J = 2`.  The quoted closed forms for the radii are definitions here, not
derived from the chain. -/

namespace MarkovScattering.RedrawVertex

open intervalIntegral

/-! ### The g-factor -/

/-- Average over `x ∈ [-1, 1]`, `⟨f⟩ = (1/2) ∫ f dx`, as in the note. -/
noncomputable def avg (f : ℝ → ℝ) : ℝ := (1 / 2) * ∫ x in (-1 : ℝ)..1, f x

/-- The weight `pref` at `κ = 0`: each of the `J` dwell phases contributes `1`. Quoted from
`explore/redraw-walker-as-particle.md` §1.2, not derived. -/
def pref0 (J : ℕ) : ℝ := ∑ _c ∈ Finset.Icc 1 J, (1 : ℝ)

/-- The monopole `G_E(0) = ⟨pref⟩ / J` at `κ = 0` (R1, quoted form). -/
noncomputable def GE0 (J : ℕ) : ℝ := avg (fun _ => pref0 J) / J

/-- The dipole `G_M(0) = -(3 n / (2 J (n+2))) ⟨pref (1 - x²)⟩` at `κ = 0` (R1, quoted form). -/
noncomputable def GM0 (n J : ℕ) : ℝ :=
  -(3 * n / (2 * J * (n + 2))) * avg (fun x => pref0 J * (1 - x ^ 2))

/-- The g-factor `g = G_M(0) / s` with spin `s = n/2`. -/
noncomputable def gFactor (n J : ℕ) : ℝ := GM0 n J / ((n : ℝ) / 2)

lemma avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg]; ring

lemma avg_one_sub_sq : avg (fun x => 1 - x ^ 2) = 2 / 3 := by
  unfold avg
  rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  norm_num

lemma pref0_eq (J : ℕ) : pref0 J = J := by simp [pref0]

/-- R1: the monopole at zero momentum transfer is `1`. -/
theorem GE0_eq_one {J : ℕ} (hJ : 1 ≤ J) : GE0 J = 1 := by
  have : (J : ℝ) ≠ 0 := by positivity
  unfold GE0
  rw [avg_const, pref0_eq]
  field_simp

/-- R1: `G_M(0) = -n/(n+2)`. -/
theorem GM0_eq {n J : ℕ} (hJ : 1 ≤ J) : GM0 n J = -(n : ℝ) / (n + 2) := by
  have hJ' : (J : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold GM0
  have : avg (fun x => pref0 J * (1 - x ^ 2)) = J * (2 / 3) := by
    rw [← avg_one_sub_sq, pref0_eq]
    unfold avg
    rw [intervalIntegral.integral_const_mul]; ring
  rw [this]
  field_simp

/-- R1: `g = -2/(n+2)` for every frame charge `n ≥ 1` and every dwell number `J ≥ 1`. -/
theorem gFactor_eq {n J : ℕ} (hn : 1 ≤ n) (hJ : 1 ≤ J) :
    gFactor n J = -2 / (n + 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold gFactor
  rw [GM0_eq hJ]
  field_simp

/-- R1: `g = -2/3` at `n = 1`. -/
theorem gFactor_one {J : ℕ} (hJ : 1 ≤ J) : gFactor 1 J = -2 / 3 := by
  rw [gFactor_eq le_rfl hJ]; norm_num

/-- R1: the difference from the Dirac value `2` is `2 (n+3)/(n+2)`. -/
theorem dirac_sub_gFactor {n J : ℕ} (hn : 1 ≤ n) (hJ : 1 ≤ J) :
    2 - gFactor n J = 2 * (n + 3) / (n + 2) := by
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [gFactor_eq hn hJ]
  field_simp
  ring

/-! ### The radii -/

/-- The charge radius squared in units of `1/m²`: `(n+3)/2 - (J²-1)/12`. Quoted closed form
(note R2; proofs/THEOREM-1.md (x.5c)), not derived here. -/
noncomputable def rE2 (n J : ℕ) : ℝ := ((n : ℝ) + 3) / 2 - ((J : ℝ) ^ 2 - 1) / 12

/-- The magnetic radius squared in units of `1/m²`: `3(n+3)/5 - (J²-1)/20`. Quoted closed form
(note R2), not derived here. -/
noncomputable def rM2 (n J : ℕ) : ℝ := 3 * ((n : ℝ) + 3) / 5 - ((J : ℝ) ^ 2 - 1) / 20

/-- R2: the charge radius vanishes exactly when `J² = 6 n + 19`. -/
theorem rE2_eq_zero_iff (n J : ℕ) : rE2 n J = 0 ↔ J ^ 2 = 6 * n + 19 := by
  unfold rE2
  constructor
  · intro h
    have : ((J ^ 2 : ℕ) : ℝ) = ((6 * n + 19 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((J : ℝ)) ^ 2 = 6 * n + 19 := by exact_mod_cast h
    linarith

/-- R2: the solutions of `J² = 6 n + 19` with `n ≤ 25`. -/
theorem zero_radius_solutions (n J : ℕ) (hn : n ≤ 25) :
    J ^ 2 = 6 * n + 19 ↔ (n, J) ∈ ({(1, 5), (5, 7), (17, 11), (25, 13)} : Finset (ℕ × ℕ)) := by
  have key : ∀ n < 26, ∀ J < 14, (J ^ 2 = 6 * n + 19 ↔
      (n, J) ∈ ({(1, 5), (5, 7), (17, 11), (25, 13)} : Finset (ℕ × ℕ))) := by decide
  constructor
  · intro h
    have hJ : J < 14 := by nlinarith
    exact (key n (by omega) J hJ).1 h
  · intro h
    have hJ : J < 14 := by simp at h; omega
    exact (key n (by omega) J hJ).2 h

/-- R2: `J² = 6 n + 19` has a solution `n` exactly when `J ≥ 5` and `J ≡ 1` or `5 (mod 6)`. -/
theorem exists_zero_radius_iff (J : ℕ) :
    (∃ n : ℕ, J ^ 2 = 6 * n + 19) ↔ 5 ≤ J ∧ (J % 6 = 1 ∨ J % 6 = 5) := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨by nlinarith, ?_⟩
    have h6 : J ^ 2 % 6 = 1 := by omega
    have : J % 6 < 6 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod] at h6
    interval_cases hr : J % 6 <;> simp_all
  · rintro ⟨h5, h⟩
    have h6 : J ^ 2 % 6 = 1 := by
      rw [Nat.pow_mod]; rcases h with h | h <;> rw [h]
    have h25 : 25 ≤ J ^ 2 := by nlinarith
    exact ⟨(J ^ 2 - 19) / 6, by omega⟩

/-! ### The Beta mean -/

/-- Integration by parts for the Beta integrals:
`(a+1) ∫ p^a (1-p)^(b+1) = (b+1) ∫ p^(a+1) (1-p)^b`. -/
lemma beta_ibp (a b : ℕ) :
    ((a : ℝ) + 1) * ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ (b + 1) =
      ((b : ℝ) + 1) * ∫ p in (0 : ℝ)..1, p ^ (a + 1) * (1 - p) ^ b := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun p : ℝ => p ^ (a + 1) * (1 - p) ^ (b + 1))
      (((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1)) - ((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b))
      x := by
    intro x _
    have h1 : HasDerivAt (fun p : ℝ => p ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * x ^ a) x := by
      simpa using hasDerivAt_pow (a + 1) x
    have h2 : HasDerivAt (fun p : ℝ => (1 - p) ^ (b + 1))
        (-(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)) x := by
      have := ((hasDerivAt_id x).const_sub 1).pow (b + 1)
      simpa using this
    have := h1.mul h2
    convert this using 1
    push_cast; ring
  have hint : IntervalIntegrable
      (fun x : ℝ => ((a : ℝ) + 1) * (x ^ a * (1 - x) ^ (b + 1)) -
        ((b : ℝ) + 1) * (x ^ (a + 1) * (1 - x) ^ b)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd hint
  simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, sub_zero] at this
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  linarith

/-- R1, the mean without quadrature: for the density `p^a (1-p)^b` on `[0,1]` (the law of
`p = (1 + ω_z)/2` on the spin-`n/2` state `u_k`, `a = k`, `b = n - k`), the mean of `2p - 1`
satisfies `(a + b + 2) ∫ (2p-1) p^a (1-p)^b = (a - b) ∫ p^a (1-p)^b`. -/
theorem beta_mean_cross (a b : ℕ) :
    ((a : ℝ) + b + 2) * ∫ p in (0 : ℝ)..1, (2 * p - 1) * (p ^ a * (1 - p) ^ b) =
      ((a : ℝ) - b) * ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ b := by
  have h := beta_ibp a b
  have e1 : ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ (b + 1) =
      (∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ b) - ∫ p in (0 : ℝ)..1, p ^ (a + 1) * (1 - p) ^ b := by
    rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; ext p; ring
  have e2 : ∫ p in (0 : ℝ)..1, (2 * p - 1) * (p ^ a * (1 - p) ^ b) =
      2 * (∫ p in (0 : ℝ)..1, p ^ (a + 1) * (1 - p) ^ b) - ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ b := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; ext p; ring
  rw [e2]
  rw [e1] at h
  linarith

/-- R1, the Beta mean in the note's form: the density of the spin-`n/2` state `u_k` in
`p = (1 + ω_z)/2` is proportional to `p^k (1-p)^(n-k)`, and the mean of the `z`-component
`ω_z = 2p - 1` is `(2k - n)/(n + 2) = 2 s_z/(n+2)`, `s_z = k - n/2`. -/
theorem beta_mean {n k : ℕ} (hk : k ≤ n) :
    (∫ p in (0 : ℝ)..1, (2 * p - 1) * (p ^ k * (1 - p) ^ (n - k))) /
        (∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ (n - k)) = (2 * (k : ℝ) - n) / (n + 2) := by
  have hpos : 0 < ∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ (n - k) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · apply Continuous.intervalIntegrable; fun_prop
    · intro x hx
      have := hx.1; have := hx.2
      have : 0 < 1 - x := by linarith
      positivity
    · norm_num
  have h := beta_mean_cross k (n - k)
  have hc : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by push_cast [hk]; ring
  rw [hc] at h
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hpos.ne' hn]
  linarith

/-! ### The slow agent -/

/-- The Dirac radius squared at `n = 1`, `r_D² = r_E² + 2` (note 1.5, quoted). -/
noncomputable def rD2 (J : ℕ) : ℝ := rE2 1 J + 2

/-- R4/R5: the slow-agent coefficient `-(4/3) r_D² + g (g - 2)/2`. -/
noncomputable def slowCoeff (rD2 g : ℝ) : ℝ := -(4 / 3) * rD2 + g * (g - 2) / 2

/-- R5: at `n = 1`, `J = 2` the coefficient is `-37/9` (with `r_D² = 15/4`, `g = -2/3`). -/
theorem slowCoeff_J2 : slowCoeff (rD2 2) (gFactor 1 2) = -37 / 9 := by
  rw [gFactor_one (by norm_num)]
  unfold slowCoeff rD2 rE2
  norm_num

/-- R5: at `n = 1`, `J = 1` the coefficient is `-40/9`. -/
theorem slowCoeff_J1 : slowCoeff (rD2 1) (gFactor 1 1) = -40 / 9 := by
  rw [gFactor_one (by norm_num)]
  unfold slowCoeff rD2 rE2
  norm_num

end MarkovScattering.RedrawVertex
