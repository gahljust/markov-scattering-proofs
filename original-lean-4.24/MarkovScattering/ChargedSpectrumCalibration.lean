import MarkovScattering.ChargedSpectrum
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The squared masses of a generating list and its pair sums determine
the complete charge spectrum under the four-point condition. -/

namespace MarkovScattering.ChargedSpectrum
noncomputable section
variable {G I : Type*} [AddCommGroup G] [Fintype I]

theorem FourPoint.mass_of_integer_combination {μ : G → ℝ} (h : FourPoint μ)
    (g : I → G) (n : I → ℤ) :
    μ (∑ i, n i • g i) =
      ∑ i, ∑ j, (n i : ℝ) * (n j : ℝ) * polar μ (g i) (g j) := by
  rw [← h.diagonal]
  simp only [map_sum, AddMonoidHom.finset_sum_apply,map_zsmul,AddMonoidHom.zsmul_apply,
    zsmul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = _ * polar μ (g i) (g j)
  change _ * (_ * polar μ _ _) = _
  rw [polar_comm μ (g j) (g i)]
  ring

/-- Equality on generators and their distinct pair sums suffices even if
the generating list has relations. Only the subgroup it generates is tested. -/
theorem equal_on_generated_charges {μ ν : G → ℝ} (hμ : FourPoint μ) (hν : FourPoint ν)
    (g : I → G) (singles : ∀ i, μ (g i) = ν (g i))
    (pairs : ∀ i j, i ≠ j → μ (g i + g j) = ν (g i + g j)) (n : I → ℤ) :
    μ (∑ i, n i • g i) = ν (∑ i, n i • g i) := by
  have he (i j : I) : polar μ (g i) (g j) = polar ν (g i) (g j) := by
    by_cases hh : i = j
    · subst j
      exact (hμ.diagonal _).trans ((singles i).trans (hν.diagonal _).symm)
    · simp only [polar,pairs i j hh,singles]
  rw [hμ.mass_of_integer_combination,hν.mass_of_integer_combination]
  simp only [he]

theorem lattice_calibration {μ ν : (I → ℤ) → ℝ} [DecidableEq I]
    (hμ : FourPoint μ) (hν : FourPoint ν)
    (singles : ∀ i, μ (Pi.single i 1) = ν (Pi.single i 1))
    (pairs : ∀ i j, i ≠ j → μ (Pi.single i 1 + Pi.single j 1) = ν (Pi.single i 1 + Pi.single j 1)) :
    μ = ν := by
  funext n
  have he : (∑ i, n i • (Pi.single i 1 : I → ℤ)) = n := by
    funext j
    classical
    simp [Pi.single_apply,Finset.sum_apply,zsmul_eq_mul]
  simpa only [he] using equal_on_generated_charges hμ hν (fun i => Pi.single i 1) singles pairs n

end
end MarkovScattering.ChargedSpectrum
