import MarkovScattering.MollerChain
import MarkovScattering.MollerObservables

/-! Massless Compton scattering and pair annihilation read through the three-state chain.

For massless Compton scattering with `s + t + u = 0`, `s > 0`, `u < 0`, the chain at the rates
`s` and `-u` is a probability chain, its stationary law has odds `s / (-u)` between the two
words, the squared moduli of the four nonzero helicity amplitudes are `4` times this word ratio
(equal electron and photon helicity) or `4` times its inverse (opposite helicity), and the
helicity-averaged spin sum is `2 (R - 2)` with `R` the return odds. The chain at the kinematic
rates `s` and `u` themselves is not a probability chain when `t ≠ 0`.
For pair annihilation with `t < 0`, `u < 0` the chain at the rates `t`, `u` is the Moller chain
and a probability chain on the whole region, with the same spin-sum formula. Finally, for real
`s, t, u` with `s + t + u = 0` and none zero, exactly one is of a sign different from the other
two, and a channel chain with rates the negatives of two invariants is a probability chain
exactly when those two invariants have the same sign.

The textbook squared amplitudes are quoted as inputs, written in `s, t, u`; each theorem here is
an identity between such an expression and a quantity of the chain. -/

namespace MarkovScattering.ComptonAnnihilation

open MarkovScattering.MollerChain MarkovScattering.MollerObservables

/-- Quoted textbook squared modulus of a nonzero massless Compton helicity amplitude with equal
electron and photon helicity: `4 s / (-u)`. -/
noncomputable def comptonSqEqual (s u : ℝ) : ℝ := 4 * (s / (-u))

/-- Quoted textbook squared modulus with opposite helicities: `4 (-u) / s`. -/
noncomputable def comptonSqOpposite (s u : ℝ) : ℝ := 4 * ((-u) / s)

/-- Quoted textbook helicity-averaged spin sum of massless Compton scattering: the four nonzero
amplitudes (two of each kind) summed and divided by `4`. -/
noncomputable def comptonSpinSum (s u : ℝ) : ℝ :=
  (2 * comptonSqEqual s u + 2 * comptonSqOpposite s u) / 4

/-- Quoted textbook squared moduli of the four nonzero massless annihilation amplitudes,
`4 t/u` and `4 u/t`. -/
noncomputable def annihilationSq (t u : ℝ) : ℝ := 4 * (t / u)

/-- Quoted textbook helicity-averaged annihilation spin sum, two amplitudes of each kind. -/
noncomputable def annihilationSpinSum (t u : ℝ) : ℝ :=
  (2 * annihilationSq t u + 2 * annihilationSq u t) / 4

/-! ### Compton scattering -/

/-- Statement 1: at rates `s`, `-u` (with `s > 0 > u`) the chain is a probability chain: its
entries are nonnegative and every row sums to `1`. -/
theorem compton_probability_chain {s t u : ℝ} (_hs : s + t + u = 0) (hs0 : 0 < s) (hu : u < 0) :
    (∀ x y, 0 ≤ Q s (-u) x y) ∧ ∀ x, ∑ y, Q s (-u) x y = 1 := by
  have h : s + -u ≠ 0 := by linarith
  refine ⟨(nonneg_iff s (-u) h).2 ?_, rowSum s (-u) h⟩
  nlinarith

/-- Statement 1: the stationary odds of the two words of the chain at `s`, `-u` equal the
word ratio `s / (-u)`. -/
theorem compton_stationary_odds {s u : ℝ} (hs0 : 0 < s) (hu : u < 0) :
    mu s (-u) State.word2 / mu s (-u) State.word1 = wordRatio s (-u) := by
  have hy : 0 < s * (-u) := by nlinarith
  have hT : 0 < T s (-u) := by
    unfold T; have : 0 < (s + -u) ^ 2 / (s * -u) := div_pos (by nlinarith) hy
    linarith
  have h1 : s ≠ 0 := hs0.ne'
  have h2 : -u ≠ 0 := by linarith
  have h3 : s + -u ≠ 0 := by linarith
  unfold mu weight wordRatio
  field_simp

/-- Statement 1: the squared modulus for equal helicities is `4` times the word ratio of the
chain at `s`, `-u` (quoted textbook expression `4 s/(-u)`). -/
theorem comptonSqEqual_eq_wordRatio (s u : ℝ) : comptonSqEqual s u = 4 * wordRatio s (-u) := rfl

/-- Statement 1: the squared modulus for opposite helicities is `4` times the word ratio of the
inverse chain, the chain at `-u`, `s` (quoted textbook expression `4 (-u)/s`). -/
theorem comptonSqOpposite_eq_wordRatio (s u : ℝ) :
    comptonSqOpposite s u = 4 * wordRatio (-u) s := rfl

/-- Statement 1: the two word ratios are inverse to each other. -/
theorem wordRatio_inverse {s u : ℝ} : wordRatio (-u) s = 1 / wordRatio s (-u) := by
  unfold wordRatio; rw [one_div_div]

/-- Statement 1: the Compton spin sum is `2 (R - 2)`, with `R` the return odds of the chain at
`s`, `-u`. -/
theorem comptonSpinSum_eq_returnOdds {s u : ℝ} (hs0 : 0 < s) (hu : u < 0) :
    comptonSpinSum s u = 2 * (returnOdds s (-u) - 2) := by
  have h1 : s ≠ 0 := hs0.ne'
  have h2 : u ≠ 0 := hu.ne
  unfold comptonSpinSum comptonSqEqual comptonSqOpposite returnOdds
  field_simp
  ring

/-- Statement 2 (corrected form): at the kinematic rates `s`, `u` themselves, with `s > 0`,
`u < 0` and `t ≠ 0` (so `C = s + u = -t ≠ 0`), the chain is not a probability chain. -/
theorem compton_datum_not_probability {s t u : ℝ} (hs : s + t + u = 0) (ht : t ≠ 0)
    (hs0 : 0 < s) (hu : u < 0) : ¬ ∀ x y, 0 ≤ Q s u x y := by
  intro H
  have h : s + u ≠ 0 := by intro h; apply ht; linarith
  have := (nonneg_iff s u h).1 H
  nlinarith

/-! ### Pair annihilation -/

/-- Statement 3: the chain at rates `t`, `u` is the Moller chain, the chain at `-t`, `-u`. -/
theorem annihilation_chain_eq_moller (t u : ℝ) : Q t u = Q (-t) (-u) := by
  funext x y
  cases x <;> cases y <;> simp only [Q] <;>
    first
    | rfl
    | (have : -t + -u = -(t + u) := by ring
       rw [this, mul_neg, neg_div_neg_eq]
       try (rw [neg_div_neg_eq]))

/-- Statement 3: on the whole region `t < 0`, `u < 0` (with `s + t + u = 0`) the chain at rates
`-t`, `-u` is a probability chain. -/
theorem annihilation_probability_chain {s t u : ℝ} (_hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    (∀ x y, 0 ≤ Q (-t) (-u) x y) ∧ ∀ x, ∑ y, Q (-t) (-u) x y = 1 := by
  have h : -t + -u ≠ 0 := by linarith
  refine ⟨(nonneg_iff (-t) (-u) h).2 ?_, rowSum (-t) (-u) h⟩
  nlinarith

/-- Statement 3: the annihilation spin sum is `2 (R - 2)`, with `R` the return odds of the
Moller chain at `-t`, `-u` (quoted textbook expression `2 (t/u + u/t)`). -/
theorem annihilationSpinSum_eq_returnOdds {t u : ℝ} (ht : t < 0) (hu : u < 0) :
    annihilationSpinSum t u = 2 * (returnOdds (-t) (-u) - 2) := by
  have h1 : t ≠ 0 := ht.ne
  have h2 : u ≠ 0 := hu.ne
  unfold annihilationSpinSum annihilationSq returnOdds
  field_simp
  ring

/-- Statement 3: the squared moduli are `4` times the Moller word ratio and its inverse. -/
theorem annihilationSq_eq_wordRatio (t u : ℝ) :
    annihilationSq t u = 4 * wordRatio (-t) (-u) ∧
      annihilationSq u t = 4 * wordRatio (-u) (-t) := by
  unfold annihilationSq wordRatio
  rw [neg_div_neg_eq, neg_div_neg_eq]
  exact ⟨rfl, rfl⟩

/-! ### The sign rule -/

/-- Statement 4: for real `s, t, u` with `s + t + u = 0`, none zero, exactly one has a sign
different from the other two: one positive and two negative, or one negative and two positive. -/
theorem sign_rule {s t u : ℝ} (hs : s + t + u = 0) (h1 : s ≠ 0) (h2 : t ≠ 0) (h3 : u ≠ 0) :
    (0 < s ∧ t < 0 ∧ u < 0) ∨ (0 < t ∧ s < 0 ∧ u < 0) ∨ (0 < u ∧ s < 0 ∧ t < 0) ∨
    (s < 0 ∧ 0 < t ∧ 0 < u) ∨ (t < 0 ∧ 0 < s ∧ 0 < u) ∨ (u < 0 ∧ 0 < s ∧ 0 < t) := by
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
    rcases lt_or_gt_of_ne h3 with c | c
  all_goals first | (exfalso; linarith) | tauto

/-- Statement 4: a channel chain with rates `-x`, `-y`, where `x + y ≠ 0` and `x, y ≠ 0`, is a
probability chain exactly when `x` and `y` are both negative or both positive. -/
theorem channel_chain_iff {x y : ℝ} (h : x + y ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ a b, 0 ≤ Q (-x) (-y) a b) ↔ (x < 0 ∧ y < 0) ∨ (0 < x ∧ 0 < y) := by
  have h' : -x + -y ≠ 0 := by intro e; apply h; linarith
  rw [nonneg_iff _ _ h']
  have : (-x) * (-y) = x * y := by ring
  rw [this]
  constructor
  · intro H
    rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b
    · exact Or.inl ⟨a, b⟩
    · nlinarith
    · nlinarith
    · exact Or.inr ⟨a, b⟩
  · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> nlinarith

/-- Statement 4: with `s + t + u = 0` and the third invariant `z` positive, a channel chain on
the other two invariants is a probability chain exactly when both are negative: the chain is
stochastic exactly when the positive invariant is not one of its channels. -/
theorem channel_chain_iff_third_positive {x y z : ℝ} (hs : x + y + z = 0) (hz : 0 < z)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ a b, 0 ≤ Q (-x) (-y) a b) ↔ x < 0 ∧ y < 0 := by
  have h : x + y ≠ 0 := by intro e; linarith
  rw [channel_chain_iff h hx hy]
  constructor
  · rintro (H | ⟨a, b⟩)
    · exact H
    · exfalso; linarith
  · exact Or.inl

end MarkovScattering.ComptonAnnihilation
