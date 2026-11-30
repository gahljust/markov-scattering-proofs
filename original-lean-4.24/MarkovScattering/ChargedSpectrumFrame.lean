import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A spectral coordinate frame for a transition matrix on a finite set. -/
namespace MarkovScattering.ChargedSpectrum.Sites
open Matrix
variable {A : Type*} [Fintype A] [DecidableEq A]

structure Frame (P : Matrix A A ℂ) where
  synth : Matrix A A ℂ
  analyze : Matrix A A ℂ
  gain : A → ℝ
  synth_analyze : synth * analyze = 1
  analyze_synth : analyze * synth = 1
  kernel_eq : P = synth * Matrix.diagonal (fun a => (gain a : ℂ)) * analyze

end MarkovScattering.ChargedSpectrum.Sites
