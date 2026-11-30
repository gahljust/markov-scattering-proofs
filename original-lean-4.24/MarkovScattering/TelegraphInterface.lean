import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Matching across a telegraph phase interface

The two components of the continuum spinor are matched with the same rule
for every unit relative bulk phase. The closed two-turn phase `W = -z`
determines the reflected flux fraction.
-/

namespace MarkovScattering.Spacetime

noncomputable section

def telegraphInterfaceDenom (q : ℝ) (z : ℂ) : ℂ :=
  1 - z * (q : ℂ) ^ 2

def telegraphInterfaceReflection (q : ℝ) (z : ℂ) : ℂ :=
  (q : ℂ) * (z - 1) / telegraphInterfaceDenom q z

def telegraphInterfaceTransmission (q : ℝ) (z : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ 2) / telegraphInterfaceDenom q z

private theorem interfaceDenom_normSq (q : ℝ) {z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq (telegraphInterfaceDenom q z) =
      (1 - q ^ 2) ^ 2 + 2 * q ^ 2 * (1 - z.re) := by
  unfold telegraphInterfaceDenom
  rw [Complex.normSq_sub, Complex.normSq_mul, hz]
  simp [pow_two, Complex.normSq_mul, Complex.normSq_ofReal, Complex.mul_re, Complex.mul_im]
  ring

private theorem interface_re_le_one {z : ℂ} (hz : Complex.normSq z = 1) : z.re ≤ 1 := by
  rw [Complex.normSq_apply] at hz
  nlinarith [sq_nonneg z.im]

private theorem interfaceDenom_pos {q : ℝ} (hq : q ^ 2 < 1) {z : ℂ}
    (hz : Complex.normSq z = 1) : 0 < Complex.normSq (telegraphInterfaceDenom q z) := by
  rw [interfaceDenom_normSq q hz]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hq))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q)) (sub_nonneg.mpr (interface_re_le_one hz)))

/-- Exact solution of the two common spinor matching equations. -/
theorem telegraphInterface_matching {q : ℝ} (hq : q ^ 2 < 1) {z : ℂ}
    (hz : Complex.normSq z = 1) (r t : ℂ) :
    (1 + r * (q : ℂ) = t ∧ (q : ℂ) + r = t * (z * (q : ℂ))) ↔
      r = telegraphInterfaceReflection q z ∧ t = telegraphInterfaceTransmission q z := by
  have hd := (Complex.normSq_pos.mp (interfaceDenom_pos hq hz))
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (eq_div_iff hd).2
      unfold telegraphInterfaceDenom
      linear_combination h₂ - z * (q : ℂ) * h₁
    · apply (eq_div_iff hd).2
      unfold telegraphInterfaceDenom
      linear_combination -h₁ + (q : ℂ) * h₂
  · rintro ⟨rfl, rfl⟩
    unfold telegraphInterfaceReflection telegraphInterfaceTransmission
    constructor <;> field_simp [hd] <;> unfold telegraphInterfaceDenom <;> ring

/-- The squared reflection amplitude in terms of the closed two-turn phase. -/
theorem telegraphInterface_reflectivity (q : ℝ) {z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq (telegraphInterfaceReflection q z) =
      (2 * q ^ 2 * (1 + (-z).re)) /
        ((1 - q ^ 2) ^ 2 + 2 * q ^ 2 * (1 + (-z).re)) := by
  unfold telegraphInterfaceReflection
  rw [Complex.normSq_div, Complex.normSq_mul, interfaceDenom_normSq q hz, Complex.normSq_sub, hz]
  simp
  ring

/-- Two first-character quarter turns close to the negative relative bulk phase. -/
theorem telegraphInterface_closedPhase (z : ℂ) : Complex.I * z * Complex.I = -z := by
  calc
    _ = Complex.I ^ 2 * z := by ring
    _ = _ := by rw [Complex.I_sq, neg_one_mul]

/-- The positive mass-shell relation converts the squared amplitude to the
momentum and flip-rate formula. -/
theorem telegraphInterface_massShell_reflectivity {g k E : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hE : 0 < E) (hShell : E ^ 2 = k ^ 2 + g ^ 2) {z : ℂ}
    (hz : Complex.normSq z = 1) :
    Complex.normSq (telegraphInterfaceReflection (g / (E + k)) z) =
      g ^ 2 * (1 + (-z).re) / (2 * k ^ 2 + g ^ 2 * (1 + (-z).re)) := by
  let q := g / (E + k)
  have hEk := add_pos hE hk
  have hq₁ : q ^ 2 < 1 := by
    dsimp [q]
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hEk)]
    nlinarith [mul_pos hE hk, sq_pos_of_pos hk]
  have hrel : g * (1 - q ^ 2) = 2 * k * q := by
    dsimp [q]
    field_simp [hEk.ne']
    linear_combination hShell
  have hsquare : g ^ 2 * (1 - q ^ 2) ^ 2 = 4 * k ^ 2 * q ^ 2 := by
    calc
      _ = (g * (1 - q ^ 2)) ^ 2 := by ring
      _ = _ := by rw [hrel]; ring
  let w := 1 + (-z).re
  have hw : 0 ≤ w := by
    simpa [w] using sub_nonneg.mpr (interface_re_le_one hz)
  change Complex.normSq (telegraphInterfaceReflection q z) = g ^ 2 * w / (2 * k ^ 2 + g ^ 2 * w)
  rw [telegraphInterface_reflectivity q hz]
  change 2 * q ^ 2 * w / ((1 - q ^ 2) ^ 2 + 2 * q ^ 2 * w) = _
  have hd₁ : 0 < (1 - q ^ 2) ^ 2 + 2 * q ^ 2 * w :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hq₁))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q)) hw)
  have hd₂ : 0 < 2 * k ^ 2 + g ^ 2 * w :=
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sq_pos_of_pos hk))
      (mul_nonneg (sq_pos_of_pos hg).le hw)
  apply (div_eq_div_iff hd₁.ne' hd₂.ne').2
  linear_combination -w * hsquare

/-- Incoming unit flux is divided between reflection and transmission. -/
theorem telegraphInterface_flux {q : ℝ} (hq : q ^ 2 < 1) {z : ℂ}
    (hz : Complex.normSq z = 1) :
    Complex.normSq (telegraphInterfaceReflection q z) +
      Complex.normSq (telegraphInterfaceTransmission q z) = 1 := by
  rw [telegraphInterface_reflectivity q hz]
  have htrans : 1 - (q : ℂ) ^ 2 = ((1 - q ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold telegraphInterfaceTransmission
  rw [Complex.normSq_div, htrans, Complex.normSq_ofReal, interfaceDenom_normSq q hz]
  simp only [Complex.neg_re, ← sub_eq_add_neg]
  have hpos := interfaceDenom_pos hq hz
  rw [interfaceDenom_normSq q hz] at hpos
  rw [← add_div, div_eq_iff hpos.ne']
  ring

end

end MarkovScattering.Spacetime
