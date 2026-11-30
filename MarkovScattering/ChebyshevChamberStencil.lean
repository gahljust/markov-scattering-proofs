import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-- The four neighboring nodes in the Chebyshev chamber numerator act diagonally on
a product of two sine modes. At a side the sine at a zero boundary contributes zero. -/
theorem MarkovScattering.ChebyshevChamber.fourNeighborSine
    (x y u v : ℝ) :
    Real.sin (x + u) * Real.sin y + Real.sin (x - u) * Real.sin y +
      Real.sin x * Real.sin (y + v) + Real.sin x * Real.sin (y - v) =
    (2 * Real.cos u + 2 * Real.cos v) * Real.sin x * Real.sin y := by
  simp only [Real.sin_add, Real.sin_sub]
  ring
