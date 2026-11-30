import MarkovScattering.GraphMomentumPolygon4

/-! Absolute convergence of the four-dimensional ordinary Euclidean bubble
with an integrand-level subtraction at zero external momentum. -/

namespace MarkovScattering.GraphMomentum.Polygon
noncomputable section
open MeasureTheory Lattice FlatLoops
open scoped BigOperators

def ordinaryBubblePropagator (m : ℝ) (k : Fin 4 → ℝ) : ℝ :=
  (m^2 + ∑ j, (k j)^2)⁻¹

/-- Ordinary Euclidean bubble minus the same bubble at zero external momentum. -/
def bubbleMomentumDifference (a b : ℝ) (p k : Fin 4 → ℝ) : ℝ :=
  ordinaryBubblePropagator a k * (ordinaryBubblePropagator b (k+p) - ordinaryBubblePropagator b k)

/-- The squared-energy difference is the coordinate expansion of 2 k · p + p^2. -/
def bubbleShiftNumerator (p k : Fin 4 → ℝ) : ℝ :=
  ∑ j, (2 * k j * p j + (p j)^2)

theorem bubbleMomentumDifference_resolvent {b : ℝ} (hb : 0 < b)
    (a : ℝ) (p k : Fin 4 → ℝ) :
    bubbleMomentumDifference a b p k =
      -bubbleShiftNumerator p k * (ordinaryBubblePropagator a k * ordinaryBubblePropagator b (k+p) * ordinaryBubblePropagator b k) := by
  have hn : (∑ j : Fin 4, ((k+p) j)^2) - (∑ j, (k j)^2) = bubbleShiftNumerator p k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply]
    ring
  have h₀ : b^2 + ∑ j, (k j)^2 ≠ 0 := by positivity
  have h₁ : b^2 + ∑ j, ((k+p) j)^2 ≠ 0 := by positivity
  unfold bubbleMomentumDifference
  have he : ordinaryBubblePropagator b (k+p) - ordinaryBubblePropagator b k = -bubbleShiftNumerator p k * (ordinaryBubblePropagator b (k+p) * ordinaryBubblePropagator b k) := by
    unfold ordinaryBubblePropagator
    field_simp [h₀, h₁]
    linarith only [hn]
  rw [he]
  ring

private theorem prop_bound {m : ℝ} (hm : 0 < m) (p k : Fin 4 → ℝ) :
    ordinaryBubblePropagator m (k+p) ≤ lineConstant m p * (1 + ‖k‖^2)⁻¹ := by
  simpa [ordinaryBubblePropagator, flatLine] using (shifted_line_bound (a := 0) hm p k
    (by intro j; simp [Real.pi_nonneg] : k ∈ box (0:ℝ)))

private theorem num_bound (p k : Fin 4 → ℝ) :
    |bubbleShiftNumerator p k| ≤ (8 * ‖p‖ + 4 * ‖p‖^2) * (1 + ‖k‖^2)^(1/2 : ℝ) := by
  have hk j : |k j| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg k)).1 le_rfl j
  have hp j : |p j| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg p)).1 le_rfl j
  let V := (1 + ‖k‖^2)^(1/2 : ℝ)
  have hVs : V = Real.sqrt (1 + ‖k‖^2) := (Real.sqrt_eq_rpow _).symm
  have hVk : ‖k‖ ≤ V := by
    rw [hVs, Real.le_sqrt (norm_nonneg _) (by positivity)]
    linarith
  have hV1 : 1 ≤ V := by
    rw [hVs, Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖k‖]
  unfold bubbleShiftNumerator
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j : Fin 4, (2 * ‖p‖ + ‖p‖^2) * V := by
      apply Finset.sum_le_sum
      intro j _
      have hprod : 2 * |k j| * |p j| ≤ 2 * ‖p‖ * V := by
        rw [mul_right_comm 2 ‖p‖]
        gcongr
        · exact (hk j).trans hVk
        · exact hp j
      have hsq : (p j)^2 ≤ ‖p‖^2 * V := by
        rw [← sq_abs (p j)]
        calc
          _ ≤ ‖p‖^2 := by gcongr; exact hp j
          _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hV1
      calc
        _ ≤ |2 * k j * p j| + |(p j)^2| := abs_add_le _ _
        _ ≤ _ := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (p j)), add_mul]
          exact add_le_add hprod hsq
    _ = _ := by simp [V]; ring

/-- For positive masses, the momentum subtraction gains one power of
spatial decay and is absolutely integrable in four dimensions. -/
theorem bubbleMomentumDifference_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : Fin 4 → ℝ) : Integrable (bubbleMomentumDifference a b p) := by
  let C := (8 * ‖p‖ + 4 * ‖p‖^2) * (lineConstant a (0 : Fin 4 → ℝ) * lineConstant b p * lineConstant b (0 : Fin 4 → ℝ))
  have hd : (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) < 5 := by
    rw [Module.finrank_fintype_fun_eq_card]
    norm_num
  have hi : Integrable (fun k : Fin 4 → ℝ => (1+‖k‖^2)^(-(5:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq hd
  apply (hi.const_mul C).mono'
  · have hc (m : ℝ) (hm : 0 < m) : Continuous (ordinaryBubblePropagator m) := by
      have e : ordinaryBubblePropagator m = fun k => flatLine m 0 k := by funext k; simp [ordinaryBubblePropagator, flatLine]
      rw [e]
      exact (continuous_flatLine hm).comp (continuous_const.prodMk continuous_id)
    exact ((hc a ha).mul (((hc b hb).comp (continuous_id.add continuous_const)).sub
      (hc b hb))).aestronglyMeasurable
  · apply ae_of_all
    intro k
    let R := 1 + ‖k‖^2
    have hR : 0 < R := by dsimp [R]; positivity
    have he₀ (m : ℝ) (hm : 0 < m) : ordinaryBubblePropagator m k ≤ lineConstant m (0 : Fin 4 → ℝ) * R⁻¹ := by
      simpa [R] using prop_bound hm (0 : Fin 4 → ℝ) k
    have h1 (m : ℝ) (q : Fin 4 → ℝ) : 0 ≤ ordinaryBubblePropagator m q := by
      unfold ordinaryBubblePropagator
      positivity
    rw [Real.norm_eq_abs, bubbleMomentumDifference_resolvent hb, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (h1 _ _) (h1 _ _)) (h1 _ _))]
    have hTri : ordinaryBubblePropagator a k * ordinaryBubblePropagator b (k+p) * ordinaryBubblePropagator b k ≤
        (lineConstant a (0 : Fin 4 → ℝ) * R⁻¹) *
        (lineConstant b p * R⁻¹) * (lineConstant b (0 : Fin 4 → ℝ) * R⁻¹) := by
      exact mul_le_mul
        (mul_le_mul (he₀ a ha) (prop_bound hb p k) (h1 _ _)
          ((h1 _ _).trans (he₀ a ha)))
        (he₀ b hb) (h1 _ _) (mul_nonneg ((h1 _ _).trans (he₀ a ha))
          ((h1 _ _).trans (prop_bound hb p k)))
    apply (mul_le_mul (num_bound p k) hTri
      (mul_nonneg (mul_nonneg (h1 _ _) (h1 _ _)) (h1 _ _))
      (by positivity)).trans
    change (8 * ‖p‖ + 4 * ‖p‖^2) * R^(1/2 : ℝ) * _ ≤ C * R^(-(5:ℝ)/2)
    have hpowers : R^(1/2 : ℝ) * R⁻¹ * R⁻¹ * R⁻¹ = R^(-(5:ℝ)/2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hR]
      congr 1
      ring
    rw [← hpowers]
    dsimp [C]
    exact le_of_eq (by ring)

@[simp] theorem bubbleMomentumDifference_zero (a b : ℝ) (k : Fin 4 → ℝ) :
    bubbleMomentumDifference a b 0 k = 0 := by
  simp [bubbleMomentumDifference]

end
end MarkovScattering.GraphMomentum.Polygon
