import Mathlib
import Definitions.Def_KellyKolmogorov_DetailedBalance
import Definitions.Def_KellyKolmogorov_KolmogorovCycle

open scoped NNReal
open KellyKolmogorov

theorem solution {𝒮 : Type*} (w : 𝒮 → 𝒮 → ℝ≥0) (π : 𝒮 → ℝ)
    (hπ : ∀ j, 0 < π j) (h : DetailedBalance π w) : KolmogorovCycle w := by
  intro n j
  let r := finRotate (n + 1)
  have hrotate : (∏ i, π (j (r i))) = ∏ i, π (j i) :=
    Fintype.prod_equiv r _ _ (fun _ => rfl)
  have hprod : (∏ i, π (j i) * (w (j i) (j (r i)) : ℝ)) =
      ∏ i, π (j (r i)) * (w (j (r i)) (j i) : ℝ) :=
    Finset.prod_congr rfl (fun i _ => h (j i) (j (r i)))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hrotate] at hprod
  have hmass : (∏ i, π (j i)) ≠ 0 :=
    (Finset.prod_pos (fun i _ => hπ (j i))).ne'
  have hw := mul_left_cancel₀ hmass hprod
  exact_mod_cast hw
