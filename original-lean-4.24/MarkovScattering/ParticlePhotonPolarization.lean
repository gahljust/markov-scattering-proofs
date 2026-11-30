import MarkovScattering.SpacetimeReflection
import Mathlib.Tactic.FinCases

/-! Maxwell polarization on a nonzero null mode along the z axis. The gauge
quotient has exactly the two complex transverse coordinates. -/

namespace MarkovScattering.ParticlePhoton

open Spacetime
open scoped BigOperators
noncomputable section

@[ext] structure FourPolarization where
  time : ℂ
  first : ℂ
  second : ℂ
  longitudinal : ℂ

/-- Lorenz gauge for an axial null wave k=(ω,0,0,ω), with ω nonzero. -/
abbrev LorenzPolarization := {u : FourPolarization // u.time = u.longitudinal}

def transverse (u : LorenzPolarization) : ℂ × ℂ := (u.val.first,u.val.second)

def representative (z : ℂ × ℂ) : LorenzPolarization := ⟨⟨0,z.1,z.2,0⟩,rfl⟩

def gaugeModeShift (k : ℝ) (t : ℂ) (u : LorenzPolarization) : LorenzPolarization :=
  ⟨⟨u.val.time+t*k, u.val.first, u.val.second, u.val.longitudinal+t*k⟩,
    congrArg (fun s => s+t*k) u.property⟩

def transverseSetoid : Setoid LorenzPolarization where
  r u v := transverse u = transverse v
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Two Lorenz polarizations represent the same photon if and only if they
differ by a multiple of its nonzero null momentum. -/
theorem same_transverse_iff_gauge (k : ℝ) (hk : k ≠ 0) (u v : LorenzPolarization) :
    transverse u = transverse v ↔ ∃ t : ℂ, gaugeModeShift k t u = v := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    let t := (v.val.time-u.val.time)/(k : ℂ)
    have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have ht : t*(k : ℂ) = v.val.time-u.val.time := div_mul_cancel₀ _ hk'
    refine ⟨t,Subtype.ext ?_⟩
    apply FourPolarization.ext
    · change u.val.time+t*k = v.val.time
      rw [ht]
      ring
    · exact h₁
    · exact h₂
    · change u.val.longitudinal+t*k = v.val.longitudinal
      rw [← u.property, ← v.property, ht]
      ring
  · rintro ⟨t,rfl⟩
    rfl

/-- The actual gauge quotient is coordinatized by two unambiguously
measurable transverse amplitudes. -/
def polarizationCoordinates : Quotient transverseSetoid ≃ (ℂ × ℂ) where
  toFun := Quotient.lift transverse (fun _ _ h => h)
  invFun := fun z => Quotient.mk transverseSetoid (representative z)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ u => exact Quotient.sound (show transverse (representative (transverse u)) = transverse u from rfl)
  right_inv _ := rfl

/-- The normalized curl on the transverse plane. -/
def axialHelicity (z : ℂ × ℂ) : ℂ × ℂ :=
  (-Complex.I*z.2,Complex.I*z.1)

def circularPlus : ℂ × ℂ := (1,Complex.I)
def circularMinus : ℂ × ℂ := (1,-Complex.I)

theorem circular_helicities :
    axialHelicity circularPlus = circularPlus ∧ axialHelicity circularMinus = -circularMinus := by
  constructor <;> apply Prod.ext <;>
    simp [axialHelicity, circularPlus, circularMinus, Complex.I_mul_I]

/-- Both helicities span the quotient. The gauge mode cannot contribute
an additional polarization. -/
theorem transverse_circular_expansion (z : ℂ × ℂ) :
    let a := (z.1-Complex.I*z.2)/2
    let b := (z.1+Complex.I*z.2)/2
    z = (a*circularPlus.1+b*circularMinus.1, a*circularPlus.2+b*circularMinus.2) := by
  dsimp [circularPlus,circularMinus]
  apply Prod.ext
  · dsimp
    ring
  · dsimp
    linear_combination z.2 * Complex.I_sq

def axialRotation (θ : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.cos θ : ℂ)*z.1-(Real.sin θ : ℂ)*z.2,
    (Real.sin θ : ℂ)*z.1+(Real.cos θ : ℂ)*z.2)

theorem circular_axial_rotation (θ : ℝ) :
    axialRotation θ circularPlus =
      (reflectionPhase (-θ)*circularPlus.1, reflectionPhase (-θ)*circularPlus.2) ∧
    axialRotation θ circularMinus =
      (reflectionPhase θ*circularMinus.1, reflectionPhase θ*circularMinus.2) := by
  constructor <;> apply Prod.ext <;>
    simp only [axialRotation,circularPlus,circularMinus,reflectionPhase,Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · ring
  · linear_combination (Real.sin θ : ℂ) * Complex.I_sq
  · ring
  · linear_combination (Real.sin θ : ℂ) * Complex.I_sq

end
end MarkovScattering.ParticlePhoton
