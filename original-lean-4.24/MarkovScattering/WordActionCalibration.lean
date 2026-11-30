import MarkovScattering.WordGeometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace MarkovScattering.WordActionCalibration

/-- The two interleavings factor into independent propagators exactly when the
recalibrated disconnected slack equals the sum of its recalibrated parts. -/
theorem grouping_iff {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    d⁻¹ * a⁻¹ + d⁻¹ * b⁻¹ = a⁻¹ * b⁻¹ ↔ d = a + b := by
  field_simp [ha.ne', hb.ne', hd.ne']
  constructor <;> intro h <;> linarith

/-- Each pair of successive append edges contributes the two reciprocal
recalibrated slacks to the reversible weight of the existing word kernel. -/
theorem mass_two_appends {m : ℕ} (F : ℝ → ℝ) (slack : Finset (Fin m) → ℝ)
    {root first last : WordChain.State m} (h₁ : WordChain.Child root first)
    (h₂ : WordChain.Child first last) :
    WordChain.mass (F ∘ slack) 1 last =
      (F (slack (WordChain.letters last)))⁻¹ *
      (F (slack (WordChain.letters first)))⁻¹ * WordChain.mass (F ∘ slack) 1 root := by
  rw [WordChain.mass_child _ _ h₂, WordChain.mass_child _ _ h₁]
  simp [mul_assoc]

/-- The two maximal words that append the opposite ends of the three-gap
alphabet before the middle gap determine one five-point tree. -/
theorem five_point_word_grouping_iff (F : ℝ → ℝ) (slack : Finset (Fin 3) → ℝ)
    {x y : ℝ} (hx : slack {0} = x) (hy : slack {2} = y)
    (hxy : slack {0, 2} = x + y)
    (hFx : 0 < F x) (hFy : 0 < F y) (hFxy : 0 < F (x + y)) :
    WordChain.mass (F ∘ slack) 1 (⟨[2, 0], by decide⟩ : WordChain.State 3) +
        WordChain.mass (F ∘ slack) 1 (⟨[0, 2], by decide⟩ : WordChain.State 3) =
        (F x)⁻¹ * (F y)⁻¹ ↔ F (x + y) = F x + F y := by
  have flip : ({2, 0} : Finset (Fin 3)) = {0, 2} := by decide
  simpa [WordChain.mass, orderWeight, flip, hx, hy, hxy] using grouping_iff hFx hFy hFxy

private theorem mul_nat_on_unit {F : ℝ → ℝ}
    (hadd : ∀ x y, 0 < x → 0 < y → x + y < 1 → F (x + y) = F x + F y)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : 0 < n) (hlt : (n : ℝ) * t < 1) :
    F ((n : ℝ) * t) = (n : ℝ) * F t := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.cast_succ, add_mul, one_mul] at hlt ⊢
      have hpos : 0 < ((k + 1 : ℕ) : ℝ) * t := by positivity
      rw [hadd _ _ hpos ht hlt, ih (by omega) (by linarith)]
      ring

/-- Positivity and restricted additivity alone force a fixed linear scale. -/
theorem linear_on_unit {F : ℝ → ℝ}
    (hpos : ∀ x, 0 < x → x < 1 → 0 < F x)
    (hadd : ∀ x y, 0 < x → 0 < y → x + y < 1 → F (x + y) = F x + F y)
    {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    F x = (2 * F (1 / 2)) * x := by
  let c : ℝ := 2 * F (1 / 2)
  have hc : 0 < c := mul_pos (by norm_num) (hpos _ (by norm_num) (by norm_num))
  have hmono {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) : F u < F v := by
    have he := hadd u (v - u) hu (sub_pos.mpr huv) (by linarith)
    have hp := hpos (v - u) (by linarith) (by linarith)
    rw [show u + (v - u) = v by ring] at he
    linarith
  have hrat (q : ℚ) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) :
      F (q : ℝ) = c * (q : ℝ) := by
    let t : ℝ := 1 / (2 * (q.den : ℝ))
    have hden : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    have ht : 0 < t := by positivity
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def _
    have hnum : 0 < q.num := by
      rw [hq] at hq₀
      have hnumReal : (0 : ℝ) < (q.num : ℝ) := by
        simpa only [zero_mul] using (lt_div_iff₀ hden).mp hq₀
      exact_mod_cast hnumReal
    let n : ℕ := 2 * q.num.toNat
    have hn : 0 < n := by dsimp [n]; omega
    have hnt : (n : ℝ) * t = q := by
      rw [hq]
      have hcast : (q.num.toNat : ℝ) = (q.num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum.le
      simp only [n, Nat.cast_mul, Nat.cast_ofNat, hcast, t]
      ring
    have hdt : (q.den : ℝ) * t = 1 / 2 := by
      dsimp [t]
      field_simp
    have hfirst := mul_nat_on_unit hadd ht n hn (by rwa [hnt])
    have hhalf := mul_nat_on_unit hadd ht q.den q.den_pos (by rw [hdt]; norm_num)
    rw [hnt] at hfirst
    rw [hdt] at hhalf
    change F (q : ℝ) = (2 * F (1 / 2)) * (q : ℝ)
    rw [hfirst, hhalf, ← hnt]
    calc
      (n : ℝ) * F t = 2 * ((q.den : ℝ) * t) * ((n : ℝ) * F t) := by rw [hdt]; ring
      _ = _ := by ring
  change F x = c * x
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hqx, hq⟩ := exists_rat_btwn (lt_min hx₁ ((lt_div_iff₀ hc).2 (by linarith)))
    have hq₁ := lt_of_lt_of_le hq (min_le_left _ _)
    have hqF := (lt_div_iff₀ hc).1 (lt_of_lt_of_le hq (min_le_right _ _))
    have hF := hmono hx₀ hqx hq₁
    rw [hrat q (hx₀.trans hqx) hq₁] at hF
    linarith
  · by_contra! h
    obtain ⟨q, hq, hqx⟩ := exists_rat_btwn (max_lt hx₀ ((div_lt_iff₀ hc).2 (by linarith)))
    have hq₀ := lt_of_le_of_lt (le_max_left _ _) hq
    have hqF := (div_lt_iff₀ hc).1 (lt_of_le_of_lt (le_max_right _ _) hq)
    have hF := hmono hq₀ hqx hx₁
    rw [hrat q hq₀ (hqx.trans hx₁)] at hF
    linarith

/-- Exact five-point grouping plus the symmetric half-slack calibration fixes
each interior erasure probability. -/
theorem calibrated_on_unit {F : ℝ → ℝ}
    (hpos : ∀ x, 0 < x → x < 1 → 0 < F x)
    (hgroup : ∀ x y, 0 < x → 0 < y → x + y < 1 →
      (F (x + y))⁻¹ * (F x)⁻¹ + (F (x + y))⁻¹ * (F y)⁻¹ = (F x)⁻¹ * (F y)⁻¹)
    (hhalf : F (1 / 2) = 1 / 2)
    {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : F x = x := by
  have hadd : ∀ a b, 0 < a → 0 < b → a + b < 1 → F (a + b) = F a + F b := by
    intro a b ha hb hab
    apply (grouping_iff (hpos a ha (by linarith)) (hpos b hb (by linarith))
      (hpos (a + b) (by positivity) hab)).mp
    exact hgroup a b ha hb hab
  rw [linear_on_unit hpos hadd hx₀ hx₁, hhalf]
  ring

/-- Testing the interleavings only for two slacks below one half already
implies the full interior calibration. These pairs fit the fixed pentagon
with all three source weights equal to one third. -/
theorem calibrated_of_half_square {F : ℝ → ℝ}
    (hpos : ∀ x, 0 < x → x < 1 → 0 < F x)
    (hgroup : ∀ x y, 0 < x → x < 1 / 2 → 0 < y → y < 1 / 2 →
      (F (x + y))⁻¹ * (F x)⁻¹ + (F (x + y))⁻¹ * (F y)⁻¹ = (F x)⁻¹ * (F y)⁻¹)
    (hhalf : F (1 / 2) = 1 / 2)
    {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : F x = x := by
  have haddHalf : ∀ a b, 0 < a → a < 1 / 2 → 0 < b → b < 1 / 2 →
      F (a + b) = F a + F b := by
    intro a b ha₀ ha₁ hb₀ hb₁
    exact (grouping_iff (hpos a ha₀ (by linarith)) (hpos b hb₀ (by linarith))
      (hpos (a + b) (by positivity) (by linarith))).mp (hgroup a b ha₀ ha₁ hb₀ hb₁)
  have hdouble {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) : F a = 2 * F (a / 2) := by
    have h := haddHalf (a / 2) (a / 2) (by positivity) (by linarith)
      (by positivity) (by linarith)
    rw [show a / 2 + a / 2 = a by ring] at h
    linarith
  have hadd : ∀ a b, 0 < a → 0 < b → a + b < 1 → F (a + b) = F a + F b := by
    intro a b ha hb hab
    have h := haddHalf (a / 2) (b / 2) (by positivity) (by linarith)
      (by positivity) (by linarith)
    rw [show a / 2 + b / 2 = (a + b) / 2 by ring] at h
    rw [hdouble (by positivity) hab, hdouble ha (by linarith), hdouble hb (by linarith), h]
    ring
  rw [linear_on_unit hpos hadd hx₀ hx₁, hhalf]
  ring

section Pentagon

open WordGeometry

private instance (S : Finset (Fin 3)) : Decidable (Interval S) := by
  unfold Interval
  infer_instance

/-- The three nonsingleton intervals all contribute one third. -/
noncomputable def pentagonWeights (_ : Finset (Fin 3)) : ℝ := 1 / 3

/-- Fix the endpoint slacks and use the slice equation for the middle gap. -/
def pentagonPoint (x y : ℝ) : Fin 3 → ℝ := ![x, 1 - x - y, y]

private theorem pentagon_terms :
    intervalTerms (Finset.univ : Finset (Fin 3)) = {{0, 1}, {1, 2}, Finset.univ} := by
  ext I
  rw [mem_intervalTerms]
  exact (show ∀ J : Finset (Fin 3), J ⊆ Finset.univ ∧ 2 ≤ J.card ∧ Interval J ↔
    J ∈ ({{0, 1}, {1, 2}, Finset.univ} : Finset (Finset (Fin 3))) by decide) I

theorem pentagon_scale : scale pentagonWeights = 1 := by
  rw [scale, pentagon_terms, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [pentagonWeights]

theorem pentagon_balance (x y : ℝ) : ∑ i, pentagonPoint x y i = scale pentagonWeights := by
  rw [pentagon_scale]
  simp [Fin.sum_univ_succ, pentagonPoint]

private theorem pentagon_left_terms :
    intervalTerms ({0, 1} : Finset (Fin 3)) = {{0, 1}} := by
  ext I
  rw [mem_intervalTerms]
  exact (show ∀ J : Finset (Fin 3), J ⊆ ({0, 1} : Finset (Fin 3)) ∧
    2 ≤ J.card ∧ Interval J ↔ J ∈ ({{0, 1}} : Finset (Finset (Fin 3))) by decide) I

private theorem pentagon_right_terms :
    intervalTerms ({1, 2} : Finset (Fin 3)) = {{1, 2}} := by
  ext I
  rw [mem_intervalTerms]
  exact (show ∀ J : Finset (Fin 3), J ⊆ ({1, 2} : Finset (Fin 3)) ∧
    2 ≤ J.card ∧ Interval J ↔ J ∈ ({{1, 2}} : Finset (Finset (Fin 3))) by decide) I

private theorem pentagon_end_terms :
    intervalTerms ({0, 2} : Finset (Fin 3)) = ∅ := by
  ext I
  rw [mem_intervalTerms]
  exact (show ∀ J : Finset (Fin 3), J ⊆ ({0, 2} : Finset (Fin 3)) ∧
    2 ≤ J.card ∧ Interval J ↔ J ∈ (∅ : Finset (Finset (Fin 3))) by decide) I

theorem pentagon_interior {x y : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1 / 2) (hy₀ : 0 < y) (hy₁ : y < 1 / 2) :
    InInterior pentagonWeights (pentagonPoint x y) := by
  intro S hS hproper hinter
  have hcases : S ∈ ({{0}, {1}, {2}, {0, 1}, {1, 2}} : Finset (Finset (Fin 3))) :=
    (show ∀ T : Finset (Fin 3), T.Nonempty → T ≠ Finset.univ → Interval T →
      T ∈ ({{0}, {1}, {2}, {0, 1}, {1, 2}} : Finset (Finset (Fin 3))) by decide)
        S hS hproper hinter
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [slack_singleton]; exact hx₀
  · rw [slack_singleton]; change 0 < 1 - x - y; linarith
  · rw [slack_singleton]; exact hy₀
  · rw [slack, pentagon_left_terms, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_singleton]
    change 0 < x + (1 - x - y) - 1 / 3
    linarith
  · rw [slack, pentagon_right_terms, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_singleton]
    change 0 < (1 - x - y) + y - 1 / 3
    linarith

private theorem pentagon_end_slack (x y : ℝ) :
    slack pentagonWeights (pentagonPoint x y) {0, 2} = x + y := by
  rw [slack, pentagon_end_terms, Finset.sum_empty, sub_zero, Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rfl

/-- Tree factorization for the word masses throughout one fixed normalized
ABHY pentagon suffices to identify the interior erasure calibration. -/
theorem calibrated_of_pentagon_words {F : ℝ → ℝ}
    (hpos : ∀ x, 0 < x → x < 1 → 0 < F x)
    (hgroup : ∀ q : Fin 3 → ℝ, (∑ i, q i) = scale pentagonWeights →
      InInterior pentagonWeights q →
      WordChain.mass (F ∘ slack pentagonWeights q) (scale pentagonWeights)
          (⟨[2, 0], by decide⟩ : WordChain.State 3) +
        WordChain.mass (F ∘ slack pentagonWeights q) (scale pentagonWeights)
          (⟨[0, 2], by decide⟩ : WordChain.State 3) =
        (F (slack pentagonWeights q {0}))⁻¹ * (F (slack pentagonWeights q {2}))⁻¹)
    (hhalf : F (1 / 2) = 1 / 2)
    {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) : F x = x := by
  refine calibrated_of_half_square hpos ?_ hhalf hx₀ hx₁
  intro a b ha₀ ha₁ hb₀ hb₁
  have h := hgroup (pentagonPoint a b) (pentagon_balance a b)
    (pentagon_interior ha₀ ha₁ hb₀ hb₁)
  have ha : slack pentagonWeights (pentagonPoint a b) {0} = a := slack_singleton _ _ _
  have hb : slack pentagonWeights (pentagonPoint a b) {2} = b := slack_singleton _ _ _
  rw [pentagon_scale, ha, hb] at h
  have hFa := hpos a ha₀ (by linarith)
  have hFb := hpos b hb₀ (by linarith)
  have hFab := hpos (a + b) (by positivity) (by linarith)
  exact (grouping_iff hFa hFb hFab).mpr
    ((five_point_word_grouping_iff F _ ha hb (pentagon_end_slack a b) hFa hFb hFab).mp h)

end Pentagon

end MarkovScattering.WordActionCalibration
