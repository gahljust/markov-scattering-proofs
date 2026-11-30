import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The common quadratic response of one colour-singlet hypercharge-half
doublet. The formulas refer to one measured radial vacuum norm and canonical
gauge kinetic normalization. They do not identify nonperturbative particle
poles or gauge-singlet asymptotic gluons. -/

namespace MarkovScattering.ParticleSpecies.Bosons
noncomputable section
open Matrix

abbrev WeakField := Fin 4 → ℝ

abbrev ColourField := Fin 8 → ℝ

abbrev GaugeField := ColourField × WeakField

/-- The second component of the doublet supplies a radial gauge slice. -/
def vacuum (r : ℝ) : Fin 2 → ℂ := ![0,(r : ℂ)]

/-- The half-hypercharge covariant action with canonical couplings. Colour
acts trivially on the doublet, by its supplied singlet representation. -/
def covariant (g gp : ℝ) (w : WeakField) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I / 2) • !![
    ((g*w 2 + gp*w 3 : ℝ) : ℂ), (g*w 0 : ℝ) - Complex.I*(g*w 1 : ℝ);
    (g*w 0 : ℝ) + Complex.I*(g*w 1 : ℝ), ((-g*w 2 + gp*w 3 : ℝ) : ℂ)]

def response (g gp r : ℝ) (u : GaugeField) : Fin 2 → ℂ :=
  covariant g gp u.2 *ᵥ vacuum r

def responseCost (g gp r : ℝ) (u : GaugeField) : ℝ :=
  Complex.normSq (response g gp r u 0) + Complex.normSq (response g gp r u 1)

/-- A single covariant response determines every charged and neutral
coefficient. The factor of two converts a quadratic action to its Hessian. -/
theorem action_from_vacuum (g gp r : ℝ) (u : GaugeField) :
    2 * responseCost g gp r u =
      r^2/2 * ((g*u.2 0)^2 + (g*u.2 1)^2 + (g*u.2 2 - gp*u.2 3)^2) := by
  simp [responseCost, response, covariant, vacuum, mulVec, dotProduct, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

def chargedMassSq (g r : ℝ) : ℝ := r^2/2*g^2

def neutralMassSq (g gp r : ℝ) : ℝ := r^2/2*(g^2+gp^2)

/-- The real weak Hessian acts in the (W1,W2,W3,B) link coordinates. -/
def weakMassAction (g gp r : ℝ) (w : WeakField) : WeakField :=
  let z := g*w 2 - gp*w 3
  (r^2/2) • ![g^2*w 0,g^2*w 1,g*z,-gp*z]

def gaugeMassAction (g gp r : ℝ) (u : GaugeField) : GaugeField :=
  (0, weakMassAction g gp r u.2)

theorem response_hessian (g gp r : ℝ) (u : GaugeField) :
    ∑ i, u.2 i * (gaugeMassAction g gp r u).2 i = 2 * responseCost g gp r u := by
  rw [action_from_vacuum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp [gaugeMassAction, weakMassAction]
  ring

def weakOne : WeakField := ![1,0,0,0]

def weakTwo : WeakField := ![0,1,0,0]

def photonAxis (g gp : ℝ) : WeakField := ![0,0,gp,g]

def zAxis (g gp : ℝ) : WeakField := ![0,0,g,-gp]

/-- The two real charged directions combine into W⁺ and W⁻ in a complex
charge basis. Both have the same mass-squared. -/
theorem charged_axes (g gp r : ℝ) :
    weakMassAction g gp r weakOne = chargedMassSq g r • weakOne ∧
    weakMassAction g gp r weakTwo = chargedMassSq g r • weakTwo := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [weakMassAction, chargedMassSq, weakOne, weakTwo, Pi.smul_apply]

theorem photon_zero (g gp r : ℝ) :
    weakMassAction g gp r (photonAxis g gp) = 0 := by
  funext i
  fin_cases i <;> simp [weakMassAction, photonAxis, mul_comm g gp]

theorem z_axis (g gp r : ℝ) :
    weakMassAction g gp r (zAxis g gp) = neutralMassSq g gp r • zAxis g gp := by
  funext i
  fin_cases i <;> simp [weakMassAction, neutralMassSq, zAxis, Pi.smul_apply] <;> ring

theorem photon_z_orthogonal (g gp : ℝ) :
    ∑ i, photonAxis g gp i * zAxis g gp i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp [photonAxis, zAxis]
  ring

/-- The chosen gauge axes exhaust the four electroweak directions. -/
theorem weak_decompose {g gp : ℝ} (hg : 0 < g) (w : WeakField) :
    w =
      w 0 • weakOne + w 1 • weakTwo +
      ((g*w 2-gp*w 3)/(g^2+gp^2)) • zAxis g gp +
      ((gp*w 2+g*w 3)/(g^2+gp^2)) • photonAxis g gp := by
  have h : g^2+gp^2 ≠ 0 := by positivity
  funext i
  fin_cases i <;> simp [weakOne, weakTwo, zAxis, photonAxis] <;>
    field_simp [h] <;> ring

/-- Exactly the photon line and all eight independent colour coordinates
are unbroken at quadratic order. -/
theorem unbroken_directions {g gp r : ℝ} (hg : 0 < g) (hr : 0 < r) (u : GaugeField) :
    gaugeMassAction g gp r u = 0 ↔ ∃ a : ℝ, u.2 = a • photonAxis g gp := by
  constructor
  · intro h
    have hw : weakMassAction g gp r u.2 = 0 := congrArg Prod.snd h
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    have h2 := congrFun hw 2
    simp only [weakMassAction, Pi.smul_apply] at h0 h1 h2
    have h0' : u.2 0 = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))).resolve_left
        (by positivity)
    have h1' : u.2 1 = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by positivity))).resolve_left
        (by positivity)
    have h2' : g*u.2 2-gp*u.2 3 = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by positivity))).resolve_left hg.ne'
    refine ⟨(gp*u.2 2+g*u.2 3)/(g^2+gp^2), ?_⟩
    simpa [h0', h1', h2'] using weak_decompose (gp := gp) hg u.2
  · rintro ⟨a,ha⟩
    apply Prod.ext
    · rfl
    · change weakMassAction g gp r u.2 = 0
      rw [ha]
      funext i
      fin_cases i <;> simp [weakMassAction, photonAxis] <;> ring_nf <;> simp

theorem electroweak_tree_relation {g gp r : ℝ} (hg : 0 < g) :
    chargedMassSq g r = neutralMassSq g gp r * (g^2/(g^2+gp^2)) := by
  have h : g^2+gp^2 ≠ 0 := by positivity
  unfold chargedMassSq neutralMassSq
  field_simp [h]

/-- The radial potential uses the same vacuum modulus measured above. The
canonically normalized displacement is h, so v = √2 r. -/
def radialPotential (coupling v h : ℝ) : ℝ :=
  coupling/4 * ((v+h)^2-v^2)^2

def radialMassSq (coupling r : ℝ) : ℝ := 4*coupling*r^2

theorem radial_expansion (coupling v h : ℝ) :
    radialPotential coupling v h =
      coupling*v^2*h^2 + coupling*v*h^3 + coupling/4*h^4 := by
  unfold radialPotential
  ring

theorem radial_same_vacuum (coupling v r : ℝ) (h : v^2 = 2*r^2) :
    2*coupling*v^2 = radialMassSq coupling r := by
  rw [h]
  unfold radialMassSq
  ring

end
end MarkovScattering.ParticleSpecies.Bosons
