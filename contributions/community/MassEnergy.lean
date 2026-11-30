import Definitions.Def_SpecialRelativity

open SpecialRelativity

theorem solution (m : ℝ) (_hm : 0 ≤ m) (v : Sp) (_hv0 : v 0 = 1)
    (hsp : spatialSpeed v < 1) :
    mink (fourMomentum m v) (fourMomentum m v) = -(m * m) := by
  let σ := (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hs₀ : 0 ≤ spatialSpeed v := Real.sqrt_nonneg _
  have hs₂ : (spatialSpeed v) ^ 2 = σ := Real.sq_sqrt hσ
  have hd : 0 < 1 - σ := by nlinarith [mul_pos (sub_pos.mpr hsp) (by linarith : 0 < 1 + spatialSpeed v)]
  have hγ : (gammaFactor (spatialSpeed v)) ^ 2 * (1 - σ) = 1 := by
    rw [gammaFactor, hs₂, div_pow, one_pow, Real.sq_sqrt hd.le, div_mul_cancel₀ _ hd.ne']
  have h₂ : (2 : Fin 4) ≠ 0 := by decide
  have h₃ : (3 : Fin 4) ≠ 0 := by decide
  calc
    _ = -(m * m) * ((gammaFactor (spatialSpeed v)) ^ 2 * (1 - σ)) := by
      norm_num [mink, fourMomentum, σ, h₂, h₃]
      ring
    _ = _ := by rw [hγ, mul_one]
