import MarkovScattering.ParticleCubeTrace
import MarkovScattering.ParticleExchangeClass

/-! The charged D7 window has the same two-mark temporal shape at one
gain, with the marks attached to its actual velocity and hand bits. -/

namespace MarkovScattering.ParticleCubeTrace.Readout

open ParticleCubeTrace ParticleExchangeClass
open scoped BigOperators

noncomputable section

def windowKernel (i j : Fin 4) : ℝ :=
  walk.trace electronWindow (electronPort i) (electronPort j)

def uniformWeight (_ : Fin 4) : ℝ := 1/4

theorem windowKernel_balanced : Balances uniformWeight windowKernel := by
  intro i j
  simp [uniformWeight, windowKernel, electron_first_return, eq_comm]

theorem centered_step (f : Fin 4 → ℝ) (hf : ∑ j, f j = 0) (i : Fin 4) :
    step windowKernel f i = (31/63 : ℝ) * f i := by
  unfold step
  calc
    _ = ∑ j : Fin 4, ((8/63 : ℝ) * f j + if j = i then (31/63 : ℝ) * f i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [windowKernel, electron_first_return]
      by_cases h : j = i
      · subst j
        simp
        ring
      · simp [h, Ne.symm h]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf, mul_zero, zero_add]
      simp

/-- The true first frame (velocity) and frame-parity (hand) marks. -/
def signedMark (a : Bool) (i : Fin 4) : ℤ :=
  if (if a then velocity else hand) (electronPort i) then 1 else -1

def mark (a : Bool) (i : Fin 4) : ℝ := signedMark a i

private theorem signedMark_centered : ∀ a, (∑ i, signedMark a i) = 0 := by decide +kernel

theorem mark_centered (a : Bool) : (∑ i, mark a i) = 0 := by
  unfold mark
  exact_mod_cast signedMark_centered a

private theorem signedMark_dot : ∀ a b,
    (∑ i, signedMark a i * signedMark b i) = if a = b then 4 else 0 := by decide +kernel

theorem marks_orthonormal (a b : Bool) :
    pairing uniformWeight (mark a) (mark b) = if a = b then 1 else 0 := by
  unfold pairing uniformWeight mark
  simp only [mul_assoc, ← Finset.mul_sum, ← Int.cast_mul, ← Int.cast_sum, signedMark_dot]
  split <;> norm_num

theorem window_correlation (a b : Bool) (n : ℕ) :
    correlation uniformWeight windowKernel (mark a) (mark b) n =
      if a = b then (31/63 : ℝ)^n else 0 := by
  rw [correlation_eigen _ _ _ _ _ (centered_step (mark b) (mark_centered b)),
    marks_orthonormal]
  split <;> simp

/-- The two measured temporal modes have the geometric shape, and the
underlying charge-window states still all have six-charge −6. -/
theorem shape_with_nonzero_charge (a : Bool) (i : Fin 4) :
    correlation uniformWeight windowKernel (mark a) (mark a) 1 = 31/63 ∧
    correlation uniformWeight windowKernel (mark a) (mark a) 2 = (31/63 : ℝ)^2 ∧
    SevenPortMatter.chargeSix (unpack (electronPort i)).1 = -6 := by
  refine ⟨by simp [window_correlation], by simp [window_correlation], ?_⟩
  exact (electron_window_ports _).2 ⟨i, rfl⟩

end
end MarkovScattering.ParticleCubeTrace.Readout
