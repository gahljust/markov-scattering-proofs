import MarkovScattering.FiniteReturn
import MarkovScattering.FivePoint
import MarkovScattering.WordChain

/-! The actual word kernel, the empty-word/leaf window, and the weighted scalar sum. -/

namespace MarkovScattering

open WordChain FiniteReturn

variable {m : ℕ}

/-- The root-to-root excursion of the stated chain, counted only at the root
and maximal words. The left side is computed from the transition probabilities. -/
theorem wordWindow_return (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ) (C : ℝ)
    (hpos : PositiveSlacks D C)
    (hupper : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) :
    meanVisits (kernel D C) (root (by omega : 0 < m)) (window (by omega)) =
      1 + C ^ (m - 1) * rootOrderSum D Finset.univ := by
  have hm' : 0 < m := by omega
  rw [meanVisits_eq (root hm') (mass D C)
    (kernel_nonneg D C hpos.1 (fun S hS hp => (hpos.2 S hS hp).le) hupper)
    (kernel_sum D C) (fun w => (mass_pos D C hpos w).le) (mass_pos D C hpos _)
    (mass_stationary D C hpos.1.ne' (fun S hS hp => (hpos.2 S hS hp).ne'))
    (reaches_root D C hpos hm'), mass_root, div_one, sum_window_mass D C hm' hm]

/-- The five-point result in terms of five propagator products with their unit
coefficients, starting from the finite kernel and the observation rule. -/
theorem fivePoint_wordWindow_return (D : Finset (Fin 3) → ℝ) (C : ℝ)
    (hpos : PositiveSlacks D C) (hupper : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C)
    (hadd : AdditiveOn threeGapPath D Finset.univ) :
    meanVisits (kernel D C) (root (by decide : 0 < 3)) (window (by decide)) =
      1 + C ^ 2 * (1 / (D {0} * D {0, 1}) + 1 / (D {1} * D {0, 1}) +
        1 / (D {1} * D {1, 2}) + 1 / (D {2} * D {1, 2}) + 1 / (D {0} * D {2})) := by
  have hall : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [wordWindow_return (by decide) D C hpos hupper, hall]
  rw [five_point_planar_scalar D (hall ▸ hadd)]
  intro T hT ht
  exact (hpos.2 T ht (fun e => hT.2 ((hall ▸ e).ge))).ne'

end MarkovScattering
