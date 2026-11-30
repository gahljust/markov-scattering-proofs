import MarkovScattering.MollerChain
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# The three-state chain with a separate scale, and heavy exchange

The kernel `QC y1 y2 C` on the empty state and the two words has mass `1/2` from the empty
state to each word, `y_i/(2C)` from word `i` to the empty state and the rest on the diagonal.
At `C = y1 + y2` it is the kernel `MollerChain.Q`. For `C ≠ 0` its rows sum to one, and for
`C > 0` all entries are nonnegative exactly when `0 ≤ y_i ≤ 2C`. For positive rates the
weights `(1, C/y1, C/y2)` are reversible and stationary, with odds `C/y1 + C/y2`.
For the exchange of a massive neutral class, with `s + t + u = 0`, rates `M² - t`, `M² - u`
and `C = s`, the odds are `s (s + 2 M²)/((M² - t)(M² - u))`; the kernel is a probability chain
exactly when both rates are at most `2 s`, and for every `t ∈ [-s, 0]` exactly when `M² ≤ s`.
At fixed `s, t, u` the odds times `M²` tend to `2 s`. With the scale `C = y1 + y2` the odds
are `(y1 + y2)²/(y1 y2) ≥ 4` and tend to `4`, so that choice does not decouple.
-/

namespace MarkovScattering.HeavyExchange

open MarkovScattering.MollerChain MarkovScattering.MollerChain.State Filter

/-- The kernel with a separate scale `C`. -/
noncomputable def QC (y1 y2 C : ℝ) : State → State → ℝ
  | empty, word1 => 1 / 2
  | empty, word2 => 1 / 2
  | word1, empty => y1 / (2 * C)
  | word2, empty => y2 / (2 * C)
  | word1, word1 => 1 - y1 / (2 * C)
  | word2, word2 => 1 - y2 / (2 * C)
  | _, _ => 0

/-- Weights `(1, C/y1, C/y2)`. -/
noncomputable def wC (y1 y2 C : ℝ) : State → ℝ
  | empty => 1
  | word1 => C / y1
  | word2 => C / y2

/-- Odds: weight off the empty state over weight on it. -/
noncomputable def oddsC (y1 y2 C : ℝ) : ℝ := (wC y1 y2 C word1 + wC y1 y2 C word2) / wC y1 y2 C empty

/-- The kernel at `C = y1 + y2` is `MollerChain.Q`. -/
theorem QC_self (y1 y2 : ℝ) : QC y1 y2 (y1 + y2) = Q y1 y2 := by
  funext x y; cases x <;> cases y <;> rfl

/-- Rows sum to one when `C ≠ 0`. -/
theorem QC_rowSum (y1 y2 C : ℝ) (_h : C ≠ 0) (x : State) : ∑ y, QC y1 y2 C x y = 1 := by
  rw [sum_state]; cases x <;> simp [QC]
  ring

/-- For `C > 0`, all entries are nonnegative iff `0 ≤ y_i ≤ 2C`. -/
theorem QC_nonneg_iff (y1 y2 C : ℝ) (hC : 0 < C) :
    (∀ x y, 0 ≤ QC y1 y2 C x y) ↔ (0 ≤ y1 ∧ y1 ≤ 2 * C) ∧ (0 ≤ y2 ∧ y2 ≤ 2 * C) := by
  have h2 : 0 < 2 * C := by linarith
  have k1 : 0 ≤ y1 / (2 * C) ↔ 0 ≤ y1 := div_nonneg_iff.trans (by constructor <;> intro h <;> aesop (add safe (by linarith)))
  have k2 : 0 ≤ y2 / (2 * C) ↔ 0 ≤ y2 := div_nonneg_iff.trans (by constructor <;> intro h <;> aesop (add safe (by linarith)))
  have l1 : y1 / (2 * C) ≤ 1 ↔ y1 ≤ 2 * C := div_le_one h2
  have l2 : y2 / (2 * C) ≤ 1 ↔ y2 ≤ 2 * C := div_le_one h2
  constructor
  · intro H
    have a := H word1 empty; have b := H word2 empty
    have c := H word1 word1; have d := H word2 word2
    simp only [QC] at a b c d
    exact ⟨⟨k1.1 a, l1.1 (by linarith)⟩, ⟨k2.1 b, l2.1 (by linarith)⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ x y
    have := k1.2 a; have := k2.2 c; have := l1.2 b; have := l2.2 d
    cases x <;> cases y <;> simp only [QC] <;> linarith

/-- Detailed balance of the weights, for positive `C` and rates. -/
theorem wC_balance (y1 y2 C : ℝ) (hC : 0 < C) (h1 : 0 < y1) (h2 : 0 < y2) (x y : State) :
    wC y1 y2 C x * QC y1 y2 C x y = wC y1 y2 C y * QC y1 y2 C y x := by
  have := hC.ne'; have := h1.ne'; have := h2.ne'
  cases x <;> cases y <;> simp only [wC, QC] <;> first | rfl | (simp; done) | field_simp

/-- The weights are stationary. -/
theorem wC_stationary (y1 y2 C : ℝ) (hC : 0 < C) (h1 : 0 < y1) (h2 : 0 < y2) (y : State) :
    ∑ x, wC y1 y2 C x * QC y1 y2 C x y = wC y1 y2 C y := by
  have : ∀ x, wC y1 y2 C x * QC y1 y2 C x y = wC y1 y2 C y * QC y1 y2 C y x :=
    fun x => wC_balance y1 y2 C hC h1 h2 x y
  simp only [this, ← Finset.mul_sum]
  rw [QC_rowSum y1 y2 C hC.ne' y, mul_one]

/-- The odds are `C/y1 + C/y2`. -/
theorem oddsC_eq (y1 y2 C : ℝ) : oddsC y1 y2 C = C / y1 + C / y2 := by
  simp [oddsC, wC]

/-- Section 2.4 (corrected): the numerator of the odds is `s (s + 2 M²)`, not `s + M²`. -/
theorem heavy_odds (s t u m : ℝ) (hs : s + t + u = 0) (hm : 0 < m) (ht : t ≤ 0) (hu : u ≤ 0) :
    oddsC (m - t) (m - u) s = s * (s + 2 * m) / ((m - t) * (m - u)) := by
  have a : 0 < m - t := by linarith
  have b : 0 < m - u := by linarith
  rw [oddsC_eq]; field_simp; nlinarith [hs]

/-- Section 2.4: at `C = s` the chain is a probability chain iff both rates are at most `2 s`. -/
theorem heavy_prob_iff (s t u m : ℝ) (_hs : s + t + u = 0) (hs0 : 0 < s) (hm : 0 < m)
    (ht : t ≤ 0) (hu : u ≤ 0) :
    (∀ x y, 0 ≤ QC (m - t) (m - u) s x y) ↔ (m - t ≤ 2 * s ∧ m - u ≤ 2 * s) := by
  rw [QC_nonneg_iff _ _ _ hs0]
  constructor
  · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨⟨by linarith, a⟩, ⟨by linarith, b⟩⟩

/-- Section 2.4 (corrected): a probability chain at every angle iff `M² ≤ s`. -/
theorem heavy_prob_all_angles (s m : ℝ) (hs0 : 0 < s) (hm : 0 < m) :
    (∀ t u : ℝ, s + t + u = 0 → -s ≤ t → t ≤ 0 → -s ≤ u → u ≤ 0 →
      ∀ x y, 0 ≤ QC (m - t) (m - u) s x y) ↔ m ≤ s := by
  constructor
  · intro H
    have := (heavy_prob_iff s (-s) 0 m (by ring) hs0 hm (by linarith) le_rfl).1
      (H (-s) 0 (by ring) le_rfl (by linarith) (by linarith) le_rfl)
    linarith [this.1, this.2]
  · intro hm' t u hs ht1 ht2 hu1 hu2
    exact (heavy_prob_iff s t u m hs hs0 hm ht2 hu2).2 ⟨by linarith, by linarith⟩

/-- Section 2.1 and 2.3: contact limit; at fixed `s, t, u` the odds times `M²` tend to `2 s`. -/
theorem contact_limit (s t u : ℝ) (_hs : s + t + u = 0) (ht : t ≤ 0) (hu : u ≤ 0) :
    Tendsto (fun m : ℝ => oddsC (m - t) (m - u) s * m) atTop (nhds (2 * s)) := by
  have hz : ∀ c : ℝ, Tendsto (fun m : ℝ => c / m) atTop (nhds 0) :=
    fun c => tendsto_const_nhds.div_atTop tendsto_id
  have g : ∀ c : ℝ, Tendsto (fun m : ℝ => 1 - c / m) atTop (nhds 1) := by
    intro c; simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hz c)
  have lim : Tendsto (fun m : ℝ => s * (1 / (1 - t / m)) + s * (1 / (1 - u / m))) atTop
      (nhds (s * (1 / 1) + s * (1 / 1))) :=
    (tendsto_const_nhds.mul ((tendsto_const_nhds.div (g t) one_ne_zero))).add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.div (g u) one_ne_zero)))
  have e : s * (1 / 1) + s * (1 / 1) = 2 * s := by ring
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
  have a : 0 < m - t := by linarith
  have b : 0 < m - u := by linarith
  rw [oddsC_eq]
  have : m - t ≠ 0 := a.ne'
  have : m - u ≠ 0 := b.ne'
  have : m ≠ 0 := hm.ne'
  field_simp

/-- Odds at `C = y1 + y2`. -/
theorem oddsC_sum (y1 y2 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2) :
    oddsC y1 y2 (y1 + y2) = (y1 + y2) ^ 2 / (y1 * y2) := by
  rw [oddsC_eq]; field_simp; ring

/-- The odds at `C = y1 + y2` are at least `4`. -/
theorem oddsC_sum_ge (y1 y2 : ℝ) (h1 : 0 < y1) (h2 : 0 < y2) :
    4 ≤ oddsC y1 y2 (y1 + y2) := by
  rw [oddsC_sum y1 y2 h1 h2, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (y1 - y2)]

/-- Section 2.4: at `C = y1 + y2` and rates `M² - t`, `M² - u` the odds tend to `4`: no decoupling. -/
theorem sum_scale_limit (s t u : ℝ) (_hs : s + t + u = 0) (ht : t ≤ 0) (hu : u ≤ 0) :
    Tendsto (fun m : ℝ => oddsC (m - t) (m - u) ((m - t) + (m - u))) atTop (nhds 4) := by
  have hz : ∀ c : ℝ, Tendsto (fun m : ℝ => c / m) atTop (nhds 0) :=
    fun c => tendsto_const_nhds.div_atTop tendsto_id
  have g : ∀ c : ℝ, Tendsto (fun m : ℝ => 1 - c / m) atTop (nhds 1) := by
    intro c; simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hz c)
  have f : Tendsto (fun m : ℝ => 2 - (t + u) / m) atTop (nhds 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (hz (t + u))
  have lim : Tendsto (fun m : ℝ => (2 - (t + u) / m) ^ 2 / ((1 - t / m) * (1 - u / m))) atTop
      (nhds (2 ^ 2 / (1 * 1))) :=
    (f.pow 2).div ((g t).mul (g u)) (by norm_num)
  have e : (2:ℝ) ^ 2 / (1 * 1) = 4 := by norm_num
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
  have a : 0 < m - t := by linarith
  have b : 0 < m - u := by linarith
  rw [oddsC_sum _ _ a b]
  have : m - t ≠ 0 := a.ne'
  have : m - u ≠ 0 := b.ne'
  have : m ≠ 0 := hm.ne'
  field_simp
  ring

end MarkovScattering.HeavyExchange
