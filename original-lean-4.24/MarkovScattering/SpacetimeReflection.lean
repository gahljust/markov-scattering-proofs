import MarkovScattering.SpacetimeCycleTrace
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The reflected biased cycle and its Fourier blocks

Write an even cycle as m cells of two consecutive sites, A and B. In the
reflected walk, the stronger bias in either direction is shared by the two
arrows within a cell. Squaring this walk gives the original biased cycle
operator followed by its transpose. The Fourier block is expressed in the
gauge that places the B site halfway through a cell, using an actual character
on the finite cell cycle.
-/

namespace MarkovScattering.Spacetime

noncomputable section

abbrev CellObservable (m : ℕ) := ZMod m → ℂ × ℂ

def cellCycleOperator (m : ℕ) (η : ℝ) (f : CellObservable m) : CellObservable m :=
  fun j => (cycleForward η * (f j).2 + cycleBackward η * (f (j - 1)).2,
    cycleForward η * (f (j + 1)).1 + cycleBackward η * (f j).1)

def cycleReflection (m : ℕ) (η : ℝ) (f : CellObservable m) : CellObservable m :=
  fun j => (cycleForward η * (f j).2 + cycleBackward η * (f (j - 1)).2,
    cycleForward η * (f j).1 + cycleBackward η * (f (j + 1)).1)

theorem cycleReflection_constant (m : ℕ) (η : ℝ) (a : ℂ) :
    cycleReflection m η (fun _ => (a, a)) = fun _ => (a, a) := by
  have hsum : (cycleForward η : ℂ) + (cycleBackward η : ℂ) = 1 := by
    exact_mod_cast cycleForward_add_backward η
  funext j
  simp [cycleReflection, ← add_mul, hsum]

/-- On the two-sublattice cycle, the reflected walk squares to P(eta) P(-eta). -/
theorem cycleReflection_square (m : ℕ) (η : ℝ) (f : CellObservable m) :
    cycleReflection m η (cycleReflection m η f) =
      cellCycleOperator m η (cellCycleOperator m (-η) f) := by
  have henergy : cycleEnergy (-η) = cycleEnergy η := by simp [cycleEnergy, add_comm]
  have h1 : cycleForward (-η) = cycleBackward η := by simp [cycleForward, cycleBackward, henergy]
  have h2 : cycleBackward (-η) = cycleForward η := by simp [cycleForward, cycleBackward, henergy]
  funext j
  apply Prod.ext <;>
    simp only [cycleReflection, cellCycleOperator, h1, h2, sub_add_cancel, add_sub_cancel_right]
  all_goals ring

/-- The complex phase with argument t. -/
def reflectionPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem reflectionPhase_add (s t : ℝ) :
    reflectionPhase (s + t) = reflectionPhase s * reflectionPhase t := by
  simp only [reflectionPhase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem reflectionPhase_zero : reflectionPhase 0 = 1 := by simp [reflectionPhase]

def reflectionHalfAngle (m : ℕ) (ell : ℤ) : ℝ := Real.pi * (ell : ℝ) / (m : ℝ)

/-- The two amplitudes multiplied by the finite-cycle character, with the
B amplitude displaced by half a cell in the Fourier gauge. -/
def reflectionCellWave (m : ℕ) [NeZero m] (ell : ℤ) (z : ℂ × ℂ) : CellObservable m :=
  fun j =>
    let chi := ZMod.stdAddChar ((ell : ZMod m) * j)
    (z.1 * chi, reflectionPhase (reflectionHalfAngle m ell) * z.2 * chi)

/-- The off-diagonal Bloch block in the half-cell gauge. -/
def reflectionFourierBlock (η θ : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((cycleForward η * reflectionPhase θ + cycleBackward η * reflectionPhase (-θ)) * z.2,
   (cycleForward η * reflectionPhase (-θ) + cycleBackward η * reflectionPhase θ) * z.1)

theorem reflectionChar_coeff (m : ℕ) [NeZero m] (ell : ℤ) :
    ZMod.stdAddChar (ell : ZMod m) = reflectionPhase (2 * reflectionHalfAngle m ell) := by
  rw [ZMod.stdAddChar_coe]
  unfold reflectionPhase reflectionHalfAngle
  push_cast
  congr 1
  ring

/-- The block is the action of the actual finite reflected operator on the
specified Fourier wave. -/
theorem cycleReflection_on_wave (m : ℕ) [NeZero m] (η : ℝ) (ell : ℤ) (z : ℂ × ℂ) :
    cycleReflection m η (reflectionCellWave m ell z) =
      reflectionCellWave m ell (reflectionFourierBlock η (reflectionHalfAngle m ell) z) := by
  let θ := reflectionHalfAngle m ell
  have hplus (j : ZMod m) :
      ZMod.stdAddChar ((ell : ZMod m) * (j + 1)) =
        ZMod.stdAddChar ((ell : ZMod m) * j) * reflectionPhase (2 * θ) := by
    rw [mul_add, mul_one, AddChar.map_add_eq_mul, reflectionChar_coeff]
  have hminus (j : ZMod m) :
      ZMod.stdAddChar ((ell : ZMod m) * (j - 1)) =
        ZMod.stdAddChar ((ell : ZMod m) * j) * reflectionPhase (-(2 * θ)) := by
    rw [mul_sub, mul_one, sub_eq_add_neg, AddChar.map_add_eq_mul, ← Int.cast_neg, reflectionChar_coeff]
    simp only [θ, reflectionHalfAngle, Int.cast_neg]
    ring_nf
  have hpos : reflectionPhase θ * reflectionPhase θ = reflectionPhase (2 * θ) := by
    rw [← reflectionPhase_add, two_mul]
  have hneg : reflectionPhase θ * reflectionPhase (-(2 * θ)) = reflectionPhase (-θ) := by
    rw [← reflectionPhase_add, show θ + -(2 * θ) = -θ by ring]
  have hunit : reflectionPhase θ * reflectionPhase (-θ) = 1 := by
    rw [← reflectionPhase_add, add_neg_cancel, reflectionPhase_zero]
  funext j
  apply Prod.ext
  · simp only [cycleReflection, reflectionCellWave, hminus, reflectionFourierBlock]
    change cycleForward η * (reflectionPhase θ * z.2 * ZMod.stdAddChar ((ell : ZMod m) * j)) +
      cycleBackward η * (reflectionPhase θ * z.2 *
        (ZMod.stdAddChar ((ell : ZMod m) * j) * reflectionPhase (-(2 * θ)))) = _
    linear_combination
      (cycleBackward η : ℂ) * z.2 * ZMod.stdAddChar ((ell : ZMod m) * j) * hneg
  · simp only [cycleReflection, reflectionCellWave, hplus, reflectionFourierBlock]
    change _ = reflectionPhase θ * ((cycleForward η * reflectionPhase (-θ) +
      cycleBackward η * reflectionPhase θ) * z.1) * ZMod.stdAddChar ((ell : ZMod m) * j)
    linear_combination -(cycleForward η : ℂ) * z.1 * ZMod.stdAddChar ((ell : ZMod m) * j) * hunit -
      (cycleBackward η : ℂ) * z.1 * ZMod.stdAddChar ((ell : ZMod m) * j) * hpos

theorem reflectionCellWave_zero_nonzero {m : ℕ} [NeZero m] (ell : ℤ)
    (z : ℂ × ℂ) (hz : z ≠ 0) : reflectionCellWave m ell z 0 ≠ 0 := by
  unfold reflectionCellWave
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, ne_eq]
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hphase : reflectionPhase (reflectionHalfAngle m ell) ≠ 0 := Complex.exp_ne_zero _
  exact hz (Prod.ext h1 ((mul_eq_zero.mp h2).resolve_left hphase))

end

end MarkovScattering.Spacetime
