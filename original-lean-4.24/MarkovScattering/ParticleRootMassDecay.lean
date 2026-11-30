import MarkovScattering.ParticleRootMassWeak
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Held-out charged-current width on the measured family modes

The rest-frame left current, three spatial vector polarizations and continuum
two-body phase-space normalization are supplied. E8 resolves the overlap
entering the current. The formula is tree level.
-/

namespace MarkovScattering.ParticleRootMass.Decay

open scoped BigOperators Matrix
open ParticleD5

noncomputable section

/-- The two left Weyl spin sums with opposite momentum along the third axis. -/
def leftDensity (E p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![E + p, 0; 0, E - p]

/-- The three rest-frame polarization insertions of the spatial left current. -/
def polarization : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

def spinTrace (E₁ E₂ p : ℝ) : ℝ :=
  ∑ k : Fin 3, (Matrix.trace
    (leftDensity E₁ p * polarization k * leftDensity E₂ (-p) * polarization k)).re

theorem spinTrace_eq (E₁ E₂ p : ℝ) : spinTrace E₁ E₂ p = 6 * E₁ * E₂ + 2 * p^2 := by
  unfold spinTrace
  simp [Fin.sum_univ_succ, Matrix.trace, leftDensity, polarization,
    Complex.mul_re, Complex.mul_im]
  ring

def discriminant (x y : ℝ) : ℝ := 1 - 2 * (x + y) + (x - y)^2

def kinematic (x y : ℝ) : ℝ := 1 - (x + y) / 2 - (x - y)^2 / 2

def energy (M x y : ℝ) : ℝ := M * (1 + x - y) / 2

def momentum (M x y : ℝ) : ℝ := M * Real.sqrt (discriminant x y) / 2

theorem discriminant_nonneg (M m n : ℝ) (hM : 0 < M) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hopen : m + n ≤ M) : 0 ≤ discriminant ((m/M)^2) ((n/M)^2) := by
  have ha : 0 ≤ 1 - ((m + n) / M)^2 := by
    have h₀ : 0 ≤ (m + n) / M := div_nonneg (add_nonneg hm hn) hM.le
    have h₁ : (m + n) / M ≤ 1 := (div_le_one hM).2 hopen
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  have hb : 0 ≤ 1 - ((m - n) / M)^2 := by
    have h₀ : -1 ≤ (m - n) / M := by rw [le_div_iff₀ hM]; linarith
    have h₁ : (m - n) / M ≤ 1 := by rw [div_le_iff₀ hM]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1 + (m - n) / M by linarith)]
  convert mul_nonneg ha hb using 1
  simp only [discriminant, add_div, sub_div]
  ring

theorem onShell_spinTrace (M x y : ℝ) (hdisc : 0 ≤ discriminant x y) :
    spinTrace (energy M x y) (energy M y x) (momentum M x y) =
      2 * M^2 * kinematic x y := by
  rw [spinTrace_eq]
  unfold energy momentum kinematic
  rw [div_pow, mul_pow, Real.sq_sqrt hdisc]
  unfold discriminant
  ring

/-- Coupling squared contributes g²/2, spin averaging contributes 1/3 and
integrated two-body phase space with the decay flux contributes p/(8πM²). -/
def fromTrace (colors g M weight x y : ℝ) : ℝ :=
  colors * (g^2/2) * weight * (spinTrace (energy M x y) (energy M y x) (momentum M x y) / 3)
    * (momentum M x y / (8 * Real.pi * M^2))

theorem fromTrace_eq (colors g M weight x y : ℝ) (hM : M ≠ 0)
    (hdisc : 0 ≤ discriminant x y) :
    fromTrace colors g M weight x y =
      colors * g^2 * M / (48 * Real.pi) * weight *
        Real.sqrt (discriminant x y) * kinematic x y := by
  unfold fromTrace
  rw [onShell_spinTrace M x y hdisc]
  unfold momentum
  field_simp [hM, Real.pi_ne_zero]
  ring

/-- Closed channels, including exact threshold, have zero width. -/
def width (colors g M m n : ℝ) (v : ℂ) : ℝ :=
  if m + n < M then fromTrace colors g M (Complex.normSq v) ((m/M)^2) ((n/M)^2)
  else 0

theorem partial_closed (colors g M m n : ℝ) (v : ℂ) (h : M ≤ m + n) :
    width colors g M m n v = 0 := if_neg (not_lt.mpr h)

theorem measured_open_partial (b : Bool) (s : Spinor) (hs : weak s.1 = 1)
    (V : Mix) (i j : Fin 3) (colors g M m n : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hopen : m + n < M) :
    let x := (m/M)^2
    let y := (n/M)^2
    width colors g M m n (rootWeakReading b s 1 V i j) =
      colors * g^2 * M / (48 * Real.pi) * Complex.normSq (V i j) *
        Real.sqrt (discriminant x y) * kinematic x y := by
  dsimp only
  have hM : 0 < M := lt_of_le_of_lt (add_nonneg hm hn) hopen
  rw [width, if_pos hopen, measured_W_frames b s hs, fromTrace_eq _ _ _ _ _ _ hM.ne'
    (discriminant_nonneg M m n hM hm hn hopen.le)]

/-- The three quark colors and single lepton port are counted on the same spinor
chart on which the measured weak reflection acts. -/
theorem weak_color_root_counts :
    (Finset.univ.filter (fun s : Spinor => weak s.1 = 1 ∧ sixElectricCharge s = 4)).card = 3 ∧
    (Finset.univ.filter (fun s : Spinor => weak s.1 = 1 ∧ sixElectricCharge s = -6)).card = 1 := by
  decide +kernel

theorem measured_row_unit_sum (b : Bool) (s : Spinor) (hs : weak s.1 = 1)
    (V : Mix) (hV : V * Vᴴ = 1) (i : Fin 3) :
    ∑ j, Complex.normSq (rootWeakReading b s 1 V i j) = 1 := by
  simp_rw [measured_W_frames b s hs V]
  have h := congrArg (fun T : Mix => T i i) hV
  have hc := congrArg Complex.re h
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj] using hc

theorem width_massless (colors g M : ℝ) (v : ℂ) (hM : 0 < M) :
    width colors g M 0 0 v = colors * (g^2 * M / (48 * Real.pi)) * Complex.normSq v := by
  rw [width, if_pos (by simpa using hM), zero_div, zero_pow (by decide),
    fromTrace_eq _ _ _ _ _ _ hM.ne' (by norm_num [discriminant])]
  simp [discriminant, kinematic, mul_div_assoc, mul_assoc]

/-- Inclusive sums in units of the massless width of one unmixed lepton.
The top row is omitted because it is closed, even in the light-mass approximation. -/
theorem massless_inclusive (b : Bool) (s : Spinor) (hs : weak s.1 = 1)
    (Q L : Mix) (hq : Q * Qᴴ = 1) (hl : L * Lᴴ = 1) :
    let units := fun (V : Mix) (i : Fin 3) =>
      ∑ j, Complex.normSq (rootWeakReading b s 1 V i j)
    let hadronic := 3 * (units Q 0 + units Q 1)
    let all := (∑ i, units L i) + hadronic
    all = 9 ∧ (∀ i, units L i / all = 1/9) ∧ hadronic / all = 2/3 := by
  dsimp only
  simp_rw [measured_row_unit_sum b s hs Q hq, measured_row_unit_sum b s hs L hl]
  norm_num

/-- A single closed heavy up-type row in the light-mass approximation. The
coupling and positive parent mass set the unit used to turn widths into ratios. -/
theorem massless_light_widths (b : Bool) (s : Spinor) (hs : weak s.1 = 1)
    (Q L : Mix) (hq : Q * Qᴴ = 1) (hl : L * Lᴴ = 1)
    (g M top : ℝ) (hM : 0 < M) (htop : M ≤ top) :
    let unit := g^2 * M / (48 * Real.pi)
    let lepton := fun i => ∑ j, width 1 g M 0 0 (rootWeakReading b s 1 L i j)
    let quark := fun i : Fin 3 => ∑ j,
      width 3 g M (if i = 2 then top else 0) 0 (rootWeakReading b s 1 Q i j)
    (∀ i, lepton i = unit) ∧ quark 0 = 3 * unit ∧ quark 1 = 3 * unit ∧
      quark 2 = 0 ∧ (∑ i, (lepton i + quark i)) = 9 * unit := by
  dsimp only
  have lepton i :
      (∑ j, width 1 g M 0 0 (rootWeakReading b s 1 L i j)) = g^2 * M / (48 * Real.pi) := by
    simp_rw [width_massless _ _ _ _ hM, ← Finset.mul_sum, measured_row_unit_sum b s hs L hl,
      one_mul, mul_one]
  have quark i :
      (∑ j, width 3 g M 0 0 (rootWeakReading b s 1 Q i j)) =
        3 * (g^2 * M / (48 * Real.pi)) := by
    simp_rw [width_massless _ _ _ _ hM, ← Finset.mul_sum, measured_row_unit_sum b s hs Q hq,
      mul_one]
  have heavy j : width 3 g M top 0 (rootWeakReading b s 1 Q 2 j) = 0 :=
    partial_closed _ _ _ _ _ _ (by simpa using htop)
  refine ⟨lepton, ?_, ?_, ?_, ?_⟩
  · simpa using quark 0
  · simpa using quark 1
  · simp [heavy]
  · have q₀ : (∑ j, width 3 g M (if (0 : Fin 3) = 2 then top else 0) 0
          (rootWeakReading b s 1 Q 0 j)) = 3 * (g^2 * M / (48 * Real.pi)) := by
        simpa using quark 0
    have q₁ : (∑ j, width 3 g M (if (1 : Fin 3) = 2 then top else 0) 0
          (rootWeakReading b s 1 Q 1 j)) = 3 * (g^2 * M / (48 * Real.pi)) := by
        simpa using quark 1
    have q₂ : (∑ j, width 3 g M (if (2 : Fin 3) = 2 then top else 0) 0
          (rootWeakReading b s 1 Q 2 j)) = 0 := by simp [heavy]
    rw [Fin.sum_univ_three, lepton, lepton, lepton, q₀, q₁, q₂]
    ring

end
end MarkovScattering.ParticleRootMass.Decay
