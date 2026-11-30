import MarkovScattering.ChargedSpectrumWalk
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-! Character-resolved squared masses of the four-state Klein translation walk.
Fourier positivity is exactly the triangle and total-gap test. -/

namespace MarkovScattering.ChargedSpectrum.Klein

noncomputable section
open scoped BigOperators
open Walk

abbrev Group := ZMod 2 × ZMod 2

def state (i : Fin 4) : Group := ![(0,0),(1,0),(0,1),(1,1)] i

def stateOrder : Fin 4 ≃ Group := Equiv.ofBijective state <| by
  constructor
  · change ∀ x y : Fin 4, state x = state y → x = y
    decide
  · change ∀ x : Group, ∃ i : Fin 4, state i = x
    decide

private def paritySign (a : ZMod 2) : ℤ := if a=0 then 1 else -1

private theorem paritySign_add : ∀ a b : ZMod 2,
    paritySign (a+b) = paritySign a * paritySign b := by decide

private def parity (a x : Group) : ZMod 2 := a.1*x.1 + a.2*x.2

/-- The four real characters, written as signs of the binary pairing. -/
def char (a : Group) : Mode Group where
  toFun x := (paritySign (parity a x) : ℂ)
  map_zero_eq_one' := by simp [parity, paritySign]
  map_add_eq_mul' x y := by
    have h : parity a (x+y) = parity a x + parity a y := by simp [parity, mul_add]; ring
    rw [h, paritySign_add]
    push_cast
    rfl

private theorem parity_separates : ∀ a b : Group,
    (∀ x : Group, paritySign (parity a x) = paritySign (parity b x)) → a = b := by
  decide

private theorem char_injective : Function.Injective char := by
  intro a b hab
  apply parity_separates a b
  intro x
  have h := DFunLike.congr_fun hab x
  change (paritySign (parity a x) : ℂ) = (paritySign (parity b x) : ℂ) at h
  exact_mod_cast h

def charOrder : Group ≃ Mode Group := Equiv.ofBijective char <| by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨char_injective, AddChar.card_eq.symm⟩

def modeOrder : Fin 4 ≃ Mode Group := stateOrder.trans charOrder

@[simp] theorem modeOrder_zero : modeOrder 0 = 0 := by
  ext x
  change (paritySign (parity (0,0) x) : ℂ) = 1
  simp [parity, paritySign]

@[simp] theorem neg_state (x : Group) : -x = x := by
  have h : ∀ x : Group, -x=x := by decide
  exact h x

@[simp] theorem neg_mode (χ : Mode Group) : -χ = χ := by
  ext x
  rw [AddChar.neg_apply, neg_state]

private def signTable (i j : Fin 4) : ℤ :=
  (![![1,1,1,1], ![1,-1,1,-1], ![1,1,-1,-1], ![1,-1,-1,1]] : Fin 4 → Fin 4 → ℤ) i j

private theorem parity_table : ∀ i j : Fin 4,
    paritySign (parity (state i) (state j)) = signTable i j := by decide

private theorem char_table (i j : Fin 4) :
    modeOrder i (state j) = (signTable i j : ℂ) := by
  exact congrArg (fun z : ℤ => (z : ℂ)) (parity_table i j)

/-- Offset followed by the three character-labelled squared-mass gaps. -/
def spectrum (b d1 d2 d3 : ℝ) (χ : Mode Group) : ℝ :=
  b + (![0,d1,d2,d3] : Fin 4 → ℝ) (modeOrder.symm χ)

@[simp] theorem spectrum_order (b d1 d2 d3 : ℝ) (i : Fin 4) :
    spectrum b d1 d2 d3 (modeOrder i) = b + (![0,d1,d2,d3] : Fin 4 → ℝ) i := by
  simp [spectrum]

/-- The actual mass of each increment under the inverse transform. -/
def increment (Λ d1 d2 d3 : ℝ) (i : Fin 4) : ℝ :=
  (![1-(d1+d2+d3)/(4*Λ), (d1+d3-d2)/(4*Λ),
    (d2+d3-d1)/(4*Λ), (d1+d2-d3)/(4*Λ)] : Fin 4 → ℝ) i

theorem inverse_fourier (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d1 d2 d3 : ℝ) (i : Fin 4) :
    invert (requiredGain b Λ (spectrum b d1 d2 d3)) (state i) =
      (increment Λ d1 d2 d3 i : ℂ) := by
  have hc : Fintype.card Group = 4 := by decide
  unfold invert
  rw [← modeOrder.sum_comp]
  simp only [hc, neg_state, requiredGain, spectrum_order, add_sub_cancel_left, char_table,
    Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty]
  fin_cases i <;> norm_num [increment, signTable] <;>
    push_cast <;>
    field_simp [show (Λ : ℂ) ≠ 0 by exact_mod_cast hΛ.ne'] <;> ring

/-- Klein-group character gaps are feasible exactly when the three triangle
inequalities and the total bound hold. This yields the unique stochastic
translation kernel, including at boundary points with vanishing increments. -/
theorem spectrum_iff (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d1 d2 d3 : ℝ) :
    (∃! p : Group → ℝ, p ∈ stdSimplex ℝ Group ∧
      (∀ x, p (-x) = p x) ∧ massSquared b Λ p = spectrum b d1 d2 d3) ↔
    d1 ≤ d2+d3 ∧ d2 ≤ d1+d3 ∧ d3 ≤ d1+d2 ∧ d1+d2+d3 ≤ 4*Λ := by
  rw [mass_spectrum_iff b hΛ]
  have hz : spectrum b d1 d2 d3 0 = b := by
    rw [← modeOrder_zero, spectrum_order]
    simp
  simp only [hz, neg_mode, forall_const, true_and]
  have hx : (∀ x : Group, (invert (requiredGain b Λ (spectrum b d1 d2 d3)) x).im = 0 ∧
      0 ≤ (invert (requiredGain b Λ (spectrum b d1 d2 d3)) x).re) ↔
      ∀ i : Fin 4, 0 ≤ increment Λ d1 d2 d3 i := by
    constructor
    · intro h i
      simpa only [inverse_fourier b hΛ, Complex.ofReal_re] using (h (state i)).2
    · intro h x
      obtain ⟨i, rfl⟩ := stateOrder.surjective x
      change (invert (requiredGain b Λ (spectrum b d1 d2 d3)) (state i)).im = 0 ∧
        0 ≤ (invert (requiredGain b Λ (spectrum b d1 d2 d3)) (state i)).re
      rw [inverse_fourier b hΛ]
      exact ⟨rfl, h i⟩
  rw [hx]
  have h4 : 0 < 4 * Λ := by positivity
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    change 0 ≤ 1-(d1+d2+d3)/(4*Λ) at h0
    change 0 ≤ (d1+d3-d2)/(4*Λ) at h1
    change 0 ≤ (d2+d3-d1)/(4*Λ) at h2
    change 0 ≤ (d1+d2-d3)/(4*Λ) at h3
    rw [sub_nonneg, div_le_iff₀ h4, one_mul] at h0
    rw [le_div_iff₀ h4, zero_mul] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1,h2,h3,ht⟩ i
    fin_cases i <;>
      norm_num [increment, sub_nonneg, div_le_iff₀ h4, le_div_iff₀ h4] <;>
      linarith

/-- In increment coordinates, this gives an explicit transition law. -/
def law (Λ d1 d2 d3 : ℝ) (x : Group) : ℝ :=
  increment Λ d1 d2 d3 (stateOrder.symm x)

theorem law_gain (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d1 d2 d3 : ℝ) :
    gain (fun x => (law Λ d1 d2 d3 x : ℂ)) = requiredGain b Λ (spectrum b d1 d2 d3) := by
  have h : (fun x => (law Λ d1 d2 d3 x : ℂ)) = invert (requiredGain b Λ (spectrum b d1 d2 d3)) := by
    funext x
    obtain ⟨i,rfl⟩ := stateOrder.surjective x
    change (increment Λ d1 d2 d3 (stateOrder.symm (stateOrder i)) : ℂ) =
      invert (requiredGain b Λ (spectrum b d1 d2 d3)) (state i)
    rw [Equiv.symm_apply_apply, inverse_fourier b hΛ]
  rw [h]
  exact funext (gain_invert _)

theorem law_mass (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d1 d2 d3 : ℝ) :
    massSquared b Λ (law Λ d1 d2 d3) = spectrum b d1 d2 d3 := by
  funext χ
  simp only [massSquared, law_gain b hΛ, requiredGain, Complex.ofReal_re]
  field_simp [hΛ.ne']
  ring

/-- Any random walk with these character gaps has exactly the displayed
increment law, even if only existence of a realization is assumed. -/
theorem law_unique (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d1 d2 d3 : ℝ)
    (p : Group → ℝ) (hp : massSquared b Λ p = spectrum b d1 d2 d3) :
    p = law Λ d1 d2 d3 := by
  have hgain : gain (fun x => (p x : ℂ)) = gain (fun x => (law Λ d1 d2 d3 x : ℂ)) := by
    funext χ
    have h := congrFun (hp.trans (law_mass b hΛ d1 d2 d3).symm) χ
    change b + Λ*(1-(gain (fun x => (p x : ℂ)) χ).re) =
      b + Λ*(1-(gain (fun x => (law Λ d1 d2 d3 x : ℂ)) χ).re) at h
    have hr : (gain (fun x => (p x : ℂ)) χ).re =
        (gain (fun x => (law Λ d1 d2 d3 x : ℂ)) χ).re := by
      have hc := (mul_left_cancel₀ hΛ.ne') (add_left_cancel h)
      linarith
    rw [← gain_real_of_even (p := p) (fun x => by rw [neg_state]),
      ← gain_real_of_even (p := law Λ d1 d2 d3) (fun x => by rw [neg_state]), hr]
  funext x
  have he := congrArg (fun a => (invert a x).re) hgain
  simpa only [invert_gain, Complex.ofReal_re] using he

theorem law_probability (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d1 d2 d3 : ℝ)
    (h : d1 ≤ d2+d3 ∧ d2 ≤ d1+d3 ∧ d3 ≤ d1+d2 ∧ d1+d2+d3 ≤ 4*Λ) :
    law Λ d1 d2 d3 ∈ stdSimplex ℝ Group := by
  obtain ⟨p, ⟨hp, _, hm⟩, _⟩ := (spectrum_iff b hΛ d1 d2 d3).2 h
  rwa [law_unique b hΛ d1 d2 d3 p hm] at hp

theorem law_rowStochastic (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d1 d2 d3 : ℝ)
    (h : d1 ≤ d2+d3 ∧ d2 ≤ d1+d3 ∧ d3 ≤ d1+d2 ∧ d1+d2+d3 ≤ 4*Λ) :
    kernel (law Λ d1 d2 d3) ∈ ZeroOneHull.rowStochastic Group Group :=
  stochastic (law_probability b hΛ d1 d2 d3 h)

/-- The labelled characters diagonalize the realized transition matrix. -/
theorem realized_mode_eigenvalue (b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (d1 d2 d3 : ℝ)
    (χ : Mode Group) (x : Group) :
    (∑ y, (kernel (law Λ d1 d2 d3) x y : ℂ) * χ y) =
      requiredGain b Λ (spectrum b d1 d2 d3) χ * χ x := by
  rw [mode_eigenvalue, law_gain b hΛ]

theorem allowed_example :
    ∃! p : Group → ℝ, p ∈ stdSimplex ℝ Group ∧
      (∀ x, p (-x) = p x) ∧ massSquared 2 1 p = spectrum 2 1 1 1 :=
  (spectrum_iff 2 (by norm_num) 1 1 1).2 (by norm_num)

theorem excluded_example :
    ¬ ∃ p : Group → ℝ, p ∈ stdSimplex ℝ Group ∧
      massSquared 2 1 p = spectrum 2 1 0 0 := by
  rintro ⟨p, hp, hm⟩
  have he : ∃! p : Group → ℝ, p ∈ stdSimplex ℝ Group ∧
      (∀ x, p (-x) = p x) ∧ massSquared 2 1 p = spectrum 2 1 0 0 := by
    refine ⟨p, ⟨hp, (fun x => by rw [neg_state]), hm⟩, ?_⟩
    intro q hq
    exact (law_unique 2 (by norm_num) 1 0 0 q hq.2.2).trans
      (law_unique 2 (by norm_num) 1 0 0 p hm).symm
  have hc := (spectrum_iff 2 (by norm_num) 1 0 0).1 he
  linarith [hc.1]

end
end MarkovScattering.ChargedSpectrum.Klein
