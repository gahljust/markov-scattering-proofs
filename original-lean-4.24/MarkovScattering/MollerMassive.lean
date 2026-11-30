import MarkovScattering.MollerObservables
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The sixteen centre-of-mass helicity amplitudes of massive electron-electron scattering as
closed forms in the return odds `R`, the word ratio `r` of the three-state chain at rates `-t`,
`-u`, and `κ = m²/p²`. Eight of the sixteen configurations carry the flip amplitude, two carry
each of the four other forms. At `κ = 0` the ten forms with a flip vanish and the other six are
`2R`, `2/r`, `2r`. The sum of the squares of the sixteen forms is `4 ((2+κ)² R (R-3) + 4 (1+R))`;
under the centre-of-mass parametrisation it equals the quoted textbook spin average in `s, t, u, m`;
at `κ = 0` it reduces to the identity `MollerObservables.spin_sum`. -/

namespace MarkovScattering.MollerMassive

open MollerObservables

/-- The five kinds of helicity configuration `(h₁ h₂; h₃ h₄)`. -/
inductive Family
  | same | kept | swapped | double | oneFlip
  deriving DecidableEq, Fintype

/-- A helicity configuration: `true` is `+`. -/
abbrev Config := Bool × Bool × Bool × Bool

/-- Kind of a configuration: all equal pairs `h₁ = h₂`, `h₃ = h₄` and `h₁ = h₃` give `same`,
`h₁ = h₂`, `h₃ = h₄`, `h₁ ≠ h₃` give `double`; `h₁ ≠ h₂`, `h₃ ≠ h₄` give `kept` if `h₁ = h₃`
and `swapped` otherwise; the remaining eight have an odd number of minus signs. -/
def family : Config → Family
  | (a, b, c, d) =>
    if a = b ∧ c = d then (if a = c then .same else .double)
    else if a ≠ b ∧ c ≠ d then (if a = c then .kept else .swapped)
    else .oneFlip

/-- The sign of a one-flip amplitude: `-1` for `(++;+-)`, `(++;-+)`, `(+-;--)`, `(-+;--)`,
`+1` for `(+-;++)`, `(-+;++)`, `(--;+-)`, `(--;-+)` (convention dependent). -/
def flipSign : Config → ℝ
  | (a, b, c, _) =>
    if a = b then (if a then -1 else 1) else (if c then 1 else -1)

/-- Closed form for equal helicities: `(2+κ) R - 2κ`. -/
noncomputable def ampSame (κ R : ℝ) : ℝ := (2 + κ) * R - 2 * κ
/-- Closed form for opposite helicities kept: `(2+κ)/r - κ`. -/
noncomputable def ampKept (κ r : ℝ) : ℝ := (2 + κ) / r - κ
/-- Closed form for opposite helicities swapped: `(2+κ) r - κ`. -/
noncomputable def ampSwapped (κ r : ℝ) : ℝ := (2 + κ) * r - κ
/-- Closed form for both lines flipped: `2κ`. -/
def ampDouble (κ : ℝ) : ℝ := 2 * κ
/-- Closed form for one flip, up to the sign `σ`: `σ √(κ(1+κ)) (1/√r - √r)`. -/
noncomputable def ampOneFlip (σ κ r : ℝ) : ℝ :=
  σ * Real.sqrt (κ * (1 + κ)) * (1 / Real.sqrt r - Real.sqrt r)

/-- The amplitude of each of the sixteen configurations. -/
noncomputable def amp (κ R r : ℝ) (h : Config) : ℝ :=
  match family h with
  | .same => ampSame κ R
  | .kept => ampKept κ r
  | .swapped => ampSwapped κ r
  | .double => ampDouble κ
  | .oneFlip => ampOneFlip (flipSign h) κ r

/-- The multiplicities: 2, 2, 2, 2 and 8 configurations. -/
theorem family_counts :
    (Finset.univ.filter (fun h : Config => family h = .same)).card = 2 ∧
    (Finset.univ.filter (fun h : Config => family h = .kept)).card = 2 ∧
    (Finset.univ.filter (fun h : Config => family h = .swapped)).card = 2 ∧
    (Finset.univ.filter (fun h : Config => family h = .double)).card = 2 ∧
    (Finset.univ.filter (fun h : Config => family h = .oneFlip)).card = 8 := by
  decide

/-- The eight one-flip configurations are exactly those with an odd number of minus signs. -/
theorem oneFlip_iff (a b c d : Bool) :
    family (a, b, c, d) = .oneFlip ↔ (xor (xor a b) (xor c d)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- At `κ = 0` the double and one-flip forms vanish. -/
theorem vanish_at_zero (r : ℝ) :
    ampDouble 0 = 0 ∧ ∀ σ, ampOneFlip σ 0 r = 0 := by
  refine ⟨by simp [ampDouble], fun σ => by simp [ampOneFlip]⟩

/-- At `κ = 0` the other forms are `2R`, `2/r`, `2r`. -/
theorem massless_forms (R r : ℝ) :
    ampSame 0 R = 2 * R ∧ ampKept 0 r = 2 / r ∧ ampSwapped 0 r = 2 * r := by
  simp [ampSame, ampKept, ampSwapped]

/-- Number of configurations whose amplitude vanishes at `κ = 0`: ten, and the other six are
the three nonvanishing families. -/
theorem massless_amp_eq (R r : ℝ) (h : Config) :
    amp 0 R r h =
      match family h with
      | .same => 2 * R
      | .kept => 2 / r
      | .swapped => 2 * r
      | .double => 0
      | .oneFlip => 0 := by
  unfold amp
  cases hf : family h <;> simp [ampSame, ampKept, ampSwapped, ampDouble, ampOneFlip]

/-- The same statement for the chain at rates `-t`, `-u`: with `R = returnOdds (-t) (-u)`,
`r = wordRatio (-t) (-u)` the three nonvanishing forms are `2R`, `2/r = 2u/t`, `2r = 2t/u`
(the values of `MollerObservables`). -/
theorem massless_chain {t u : ℝ} :
    ampSame 0 (returnOdds (-t) (-u)) = 2 * returnOdds (-t) (-u) ∧
    ampKept 0 (wordRatio (-t) (-u)) = 2 * (u / t) ∧
    ampSwapped 0 (wordRatio (-t) (-u)) = 2 * (t / u) := by
  rw [wordRatio_eq]
  refine ⟨by simp [ampSame], ?_, by simp [ampSwapped]⟩
  unfold ampKept
  rw [div_div_eq_mul_div]
  ring

/-- The sum of the squares of the sixteen amplitudes. -/
noncomputable def sumSq (κ R r : ℝ) : ℝ := ∑ h : Config, amp κ R r h ^ 2

/-- The spin sum: one quarter of the sum over the sixteen configurations. -/
noncomputable def spinSum (κ R r : ℝ) : ℝ := sumSq κ R r / 4

/-- The square of the one-flip amplitude is `κ(1+κ)(R-4)` once `R = r + 2 + 1/r`. -/
theorem oneFlip_sq {σ κ r : ℝ} (hσ : σ ^ 2 = 1) (hκ : 0 ≤ κ) (hr : 0 < r) :
    ampOneFlip σ κ r ^ 2 = κ * (1 + κ) * (r + 1 / r - 2) := by
  unfold ampOneFlip
  have h1 : Real.sqrt (κ * (1 + κ)) ^ 2 = κ * (1 + κ) := Real.sq_sqrt (by positivity)
  have : (1 / Real.sqrt r - Real.sqrt r) ^ 2 = r + 1 / r - 2 := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 < x ∧ r = x ^ 2 := ⟨Real.sqrt r, Real.sqrt_pos.2 hr,
      (Real.sq_sqrt hr.le).symm⟩
    rw [Real.sqrt_sq hx.le]
    field_simp
    ring
  calc (σ * Real.sqrt (κ * (1 + κ)) * (1 / Real.sqrt r - Real.sqrt r)) ^ 2
      = σ ^ 2 * Real.sqrt (κ * (1 + κ)) ^ 2 * (1 / Real.sqrt r - Real.sqrt r) ^ 2 := by ring
    _ = _ := by rw [hσ, h1, this]; ring

theorem flipSign_sq (h : Config) : flipSign h ^ 2 = 1 := by
  obtain ⟨a, b, c, d⟩ := h
  cases a <;> cases b <;> cases c <;> cases d <;> simp [flipSign]

/-- The spin sum in `R` and `κ`: with `R = r + 2 + 1/r`, `r > 0`, `κ ≥ 0`,
`(1/4) Σ |M|² = (2+κ)² R (R-3) + 4 (1+R)`. -/
theorem spinSum_eq {κ R r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hR : R = r + 2 + 1 / r) :
    spinSum κ R r = (2 + κ) ^ 2 * R * (R - 3) + 4 * (1 + R) := by
  have key : ∀ h : Config, family h = .oneFlip →
      ampOneFlip (flipSign h) κ r ^ 2 = κ * (1 + κ) * (R - 4) := by
    intro h hh
    rw [oneFlip_sq (flipSign_sq h) hκ hr, hR]; ring
  unfold spinSum sumSq
  have e : ∀ h : Config, amp κ R r h ^ 2 =
      match family h with
      | .same => ampSame κ R ^ 2
      | .kept => ampKept κ r ^ 2
      | .swapped => ampSwapped κ r ^ 2
      | .double => ampDouble κ ^ 2
      | .oneFlip => κ * (1 + κ) * (R - 4) := by
    intro h
    have := key h
    unfold amp
    cases hf : family h <;> simp
    exact this hf
  simp only [e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, family]
  simp
  have hr' : r ≠ 0 := hr.ne'
  subst hR
  unfold ampSame ampKept ampSwapped ampDouble
  field_simp
  ring

section Quoted

/-- The quoted textbook spin average `(1/4) Σ |M|²` of massive Moller scattering at `e = 1`,
in `s, t, u, m` (Berestetskii-Lifshitz-Pitaevskii, as recalled; quoted, not derived here):
`2 [ ((s-2m²)² + (u-2m²)² + 4m² t)/t² + ((s-2m²)² + (t-2m²)² + 4m² u)/u²
  + 2 (s-2m²)(s-6m²)/(t u) ]`. -/
noncomputable def quotedSpin (s t u m : ℝ) : ℝ :=
  2 * (((s - 2 * m ^ 2) ^ 2 + (u - 2 * m ^ 2) ^ 2 + 4 * m ^ 2 * t) / t ^ 2
    + ((s - 2 * m ^ 2) ^ 2 + (t - 2 * m ^ 2) ^ 2 + 4 * m ^ 2 * u) / u ^ 2
    + 2 * (s - 2 * m ^ 2) * (s - 6 * m ^ 2) / (t * u))

/-- Centre-of-mass invariants at momentum `p`, mass `m`, angle `θ`: `s = 4 (p² + m²)`. -/
def cmS (p m : ℝ) : ℝ := 4 * (p ^ 2 + m ^ 2)
/-- `t = -4 p² sin²(θ/2)`. -/
noncomputable def cmT (p θ : ℝ) : ℝ := -4 * p ^ 2 * Real.sin (θ / 2) ^ 2
/-- `u = -4 p² cos²(θ/2)`. -/
noncomputable def cmU (p θ : ℝ) : ℝ := -4 * p ^ 2 * Real.cos (θ / 2) ^ 2

/-- The quoted textbook expression equals the spin sum of the closed forms: with
`κ = m²/p²`, `R`, `r` the return odds and word ratio at rates `-t`, `-u`. -/
theorem quoted_eq_spinSum {p m θ : ℝ} (hp : 0 < p) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    quotedSpin (cmS p m) (cmT p θ) (cmU p θ) m =
      spinSum (m ^ 2 / p ^ 2) (returnOdds (-cmT p θ) (-cmU p θ)) (wordRatio (-cmT p θ) (-cmU p θ)) := by
  have hsx : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcx : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : cmT p θ < 0 := by unfold cmT; nlinarith [mul_pos hp hp, mul_pos (mul_pos hp hp) (mul_pos hsx hsx)]
  have hu : cmU p θ < 0 := by unfold cmU; nlinarith [mul_pos hp hp, mul_pos (mul_pos hp hp) (mul_pos hcx hcx)]
  have hC : 4 * p ^ 2 + cmT p θ + cmU p θ = 0 := by
    unfold cmT cmU
    have := Real.sin_sq_add_cos_sq (θ / 2)
    linear_combination (-4 * p ^ 2) * this
  have hR := returnOdds_eq hC ht hu
  have hrr := returnOdds_eq_ratio ht hu
  have hrpos := wordRatio_pos ht hu
  rw [spinSum_eq (by positivity) hrpos hrr, hR]
  have hx := Real.sin_sq_add_cos_sq (θ / 2)
  have hp' : p ≠ 0 := hp.ne'
  have hs' : Real.sin (θ / 2) ^ 2 ≠ 0 := by positivity
  have hc' : Real.cos (θ / 2) ^ 2 ≠ 0 := by positivity
  unfold quotedSpin cmS cmT cmU
  have hy : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by linarith
  rw [hy] at hc' ⊢
  generalize Real.sin (θ / 2) ^ 2 = x at hs' hc' ⊢
  have hm : (1 - x) ≠ 0 := hc'
  field_simp
  ring

end Quoted

section Massless

/-- At `κ = 0`, the spin sum is `2 (R² + r² + (1/r)²)`, which equals
`2 [(s²+u²)/t² + (s²+t²)/u² + 2s²/(tu)]` by `MollerObservables.spin_sum`. -/
theorem massless_spinSum {s t u : ℝ} (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    spinSum 0 (returnOdds (-t) (-u)) (wordRatio (-t) (-u)) =
        2 * (returnOdds (-t) (-u) ^ 2 + wordRatio (-t) (-u) ^ 2
          + (1 / wordRatio (-t) (-u)) ^ 2) ∧
    spinSum 0 (returnOdds (-t) (-u)) (wordRatio (-t) (-u)) =
        2 * ((s ^ 2 + u ^ 2) / t ^ 2 + (s ^ 2 + t ^ 2) / u ^ 2 + 2 * s ^ 2 / (t * u)) := by
  have hrpos := wordRatio_pos ht hu
  have hrr := returnOdds_eq_ratio ht hu
  have h := spinSum_eq (κ := 0) le_rfl hrpos hrr
  obtain ⟨h1, h2⟩ := spin_sum hs ht hu
  constructor
  · rw [h]; nlinarith [h1]
  · rw [h]; nlinarith [h1, h2]

end Massless

end MarkovScattering.MollerMassive
