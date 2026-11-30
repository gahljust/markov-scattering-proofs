import MarkovScattering.ChebyshevChamberStencil
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The two numerator formulas for consecutive Chebyshev chambers

The four axial neighbors of an odd grid center determine the weighted
Morrow–Patterson interpolation formula. Sending each noninterior neighbor
to its Dirichlet zero gives the diagonal sine multiplier. The resulting
identity compares the two written numerators at every real point and
for every degree; identification of the common form by its oriented
residues is a further geometric question.
-/

namespace MarkovScattering.ChebyshevChamber

open scoped BigOperators
open Real Polynomial.Chebyshev

noncomputable section

/-- The four lattice coordinates at distance one from a chamber center. -/
def axialNeighbors (a b : ℤ) : Finset (ℤ × ℤ) :=
  {(a + 1, b), (a - 1, b), (a, b + 1), (a, b - 1)}

/-- Even interior nodes among the four neighboring lattice coordinates. -/
def interiorNeighbors (m n a b : ℤ) : Finset (ℤ × ℤ) :=
  (axialNeighbors a b).filter fun z =>
    0 < z.1 ∧ z.1 < m ∧ 0 < z.2 ∧ z.2 < n ∧ (z.1 + z.2) % 2 = 0

/-- The positive mode indices for total polynomial degree at most `d - 3`. -/
def triangleModes (d : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 (d - 1)) ×ˢ (Finset.Icc 1 (d - 1))).filter
    fun k => k.1 + k.2 ≤ d - 1

/-- The angle of grid coordinate `j` in a direction with endpoint index `d`. -/
def gridAngle (d j : ℤ) : ℝ := (j : ℝ) * (π / (d : ℝ))

/-- The product of the two Dirichlet sine modes at a grid coordinate. -/
def sineMode (m n : ℤ) (k z : ℤ × ℤ) : ℝ :=
  sin ((k.1 : ℝ) * gridAngle m z.1) * sin ((k.2 : ℝ) * gridAngle n z.2)

/-- The eigenvalue of the four-neighbor stencil on the sine mode. -/
def sineMultiplier (m n : ℤ) (k : ℤ × ℤ) : ℝ :=
  2 * cos (gridAngle m k.1) + 2 * cos (gridAngle n k.2)

/-- The product of the two second-kind Chebyshev polynomials of a mode. -/
def modePolynomial (k : ℤ × ℤ) (x y : ℝ) : ℝ :=
  (U ℝ (k.1 - 1)).eval x * (U ℝ (k.2 - 1)).eval y

/-- The Morrow–Patterson interpolation kernel at the grid node `z`. -/
def nodeCardinal (d : ℤ) (z : ℤ × ℤ) (x y : ℝ) : ℝ :=
  8 * sin (gridAngle d z.1) ^ 2 * sin (gridAngle (d - 1) z.2) ^ 2 /
      ((d : ℝ) * ((d - 1 : ℤ) : ℝ)) *
    ∑ k ∈ triangleModes d,
      modePolynomial k (cos (gridAngle d z.1)) (cos (gridAngle (d - 1) z.2)) *
      modePolynomial k x y

/-- Formula (1), the numerator as the weighted sum of neighboring cardinal functions. -/
def neighborNumerator (d a b : ℤ) (x y : ℝ) : ℝ :=
  (-1 : ℝ) ^ a * ((d : ℝ) * ((d - 1 : ℤ) : ℝ)) *
    ∑ z ∈ interiorNeighbors d (d - 1) a b,
      nodeCardinal d z x y / (sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2))

/-- Formula (2), the numerator in second-kind Chebyshev modes. -/
def spectralNumerator (d a b : ℤ) (x y : ℝ) : ℝ :=
  8 * (-1 : ℝ) ^ a *
    ∑ k ∈ triangleModes d,
      sineMultiplier d (d - 1) k * sineMode d (d - 1) k (a, b) * modePolynomial k x y

private theorem sin_grid_ne_zero {d j : ℤ} (hj : 0 < j) (hjd : j < d) :
    sin (gridAngle d j) ≠ 0 := by
  have hpos : 0 < (d : ℝ) := by exact_mod_cast (hj.trans hjd)
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hjlt : (j : ℝ) < d := by exact_mod_cast hjd
  apply (sin_pos_of_pos_of_lt_pi (mul_pos hjpos (div_pos pi_pos hpos)) _).ne'
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ hpos).2 (by nlinarith [Real.pi_pos])

private theorem boundary_mode_zero (d k j : ℤ) (hd : 0 < d) (hj : j = 0 ∨ j = d) :
    sin ((k : ℝ) * gridAngle d j) = 0 := by
  rcases hj with hj | hj
  · simp [hj, gridAngle]
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hj, gridAngle, mul_div_cancel₀ _ hd', sin_int_mul_pi]

private theorem mode_at_neighbor_eq (m n a b : ℤ) (k z : ℤ × ℤ)
    (ha : 0 < a) (ha' : a < m) (hb : 0 < b) (hb' : b < n)
    (hodd : (a + b) % 2 = 1) (hz : z ∈ axialNeighbors a b) :
    (if 0 < z.1 ∧ z.1 < m ∧ 0 < z.2 ∧ z.2 < n ∧ (z.1 + z.2) % 2 = 0
      then sineMode m n k z else 0) = sineMode m n k z := by
  have hrange : 0 ≤ z.1 ∧ z.1 ≤ m ∧ 0 ≤ z.2 ∧ z.2 ≤ n ∧ (z.1 + z.2) % 2 = 0 := by
    simp only [axialNeighbors, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp <;> omega
  split
  · rfl
  · rename_i hn
    have hboundary : (z.1 = 0 ∨ z.1 = m) ∨ (z.2 = 0 ∨ z.2 = n) := by omega
    rcases hboundary with h | h
    · rw [sineMode, boundary_mode_zero m k.1 z.1 (ha.trans ha') h, zero_mul]
    · rw [sineMode, boundary_mode_zero n k.2 z.2 (hb.trans hb') h, mul_zero]

/-- The sum over actual node neighbors equals the diagonal sine-mode value.
The excluded boundary coordinates have zero sine value. -/
theorem sum_interiorNeighbors_sineMode (m n a b : ℤ) (k : ℤ × ℤ)
    (ha : 0 < a) (ha' : a < m) (hb : 0 < b) (hb' : b < n)
    (hodd : (a + b) % 2 = 1) :
    (∑ z ∈ interiorNeighbors m n a b, sineMode m n k z) =
      sineMultiplier m n k * sineMode m n k (a, b) := by
  classical
  rw [interiorNeighbors, Finset.sum_filter]
  calc
    _ = ∑ z ∈ axialNeighbors a b, sineMode m n k z := by
      exact Finset.sum_congr rfl fun z hz => mode_at_neighbor_eq m n a b k z ha ha' hb hb' hodd hz
    _ = _ := by
      have hx : ((a + 1, b) : ℤ × ℤ) ∉ ({(a - 1, b), (a, b + 1), (a, b - 1)} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      have hx' : ((a - 1, b) : ℤ × ℤ) ∉ ({(a, b + 1), (a, b - 1)} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      have hy : ((a, b + 1) : ℤ × ℤ) ∉ ({(a, b - 1)} : Finset _) := by
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        omega
      have add_phase (d j r : ℤ) :
          (r : ℝ) * gridAngle d (j + 1) = (r : ℝ) * gridAngle d j + gridAngle d r := by
        unfold gridAngle
        push_cast
        ring
      have sub_phase (d j r : ℤ) :
          (r : ℝ) * gridAngle d (j - 1) = (r : ℝ) * gridAngle d j - gridAngle d r := by
        unfold gridAngle
        push_cast
        ring
      rw [axialNeighbors, Finset.sum_insert hx, Finset.sum_insert hx', Finset.sum_insert hy,
        Finset.sum_singleton]
      simp only [sineMode, sineMultiplier, add_phase, sub_phase]
      rw [← add_assoc, ← add_assoc]
      simpa only [mul_assoc] using fourNeighborSine
        ((k.1 : ℝ) * gridAngle m a) ((k.2 : ℝ) * gridAngle n b)
        (gridAngle m k.1) (gridAngle n k.2)

private theorem weighted_node_mode (d : ℤ) (z : ℤ × ℤ) (x y : ℝ)
    (h₁ : 0 < z.1) (h₂ : z.1 < d) (h₃ : 0 < z.2) (h₄ : z.2 < d - 1) :
    ((d : ℝ) * ((d - 1 : ℤ) : ℝ)) *
        (nodeCardinal d z x y / (sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2))) =
      8 * ∑ k ∈ triangleModes d, sineMode d (d - 1) k z * modePolynomial k x y := by
  have hsin := sin_grid_ne_zero h₁ h₂
  have hsin' := sin_grid_ne_zero h₃ h₄
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (h₁.trans h₂).ne'
  have hd' : ((d - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (h₃.trans h₄).ne'
  unfold nodeCardinal
  calc
    _ = 8 * (sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2) *
        ∑ k ∈ triangleModes d,
          modePolynomial k (cos (gridAngle d z.1)) (cos (gridAngle (d - 1) z.2)) *
            modePolynomial k x y) := by
      field_simp
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hs (s : ℝ) (r : ℤ) : (U ℝ (r - 1)).eval (cos s) * sin s = sin ((r : ℝ) * s) := by
        convert U_real_cos s (r - 1) using 2
        push_cast
        ring
      unfold modePolynomial sineMode
      rw [show sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2) *
          ((U ℝ (k.1 - 1)).eval (cos (gridAngle d z.1)) *
            (U ℝ (k.2 - 1)).eval (cos (gridAngle (d - 1) z.2)) *
            ((U ℝ (k.1 - 1)).eval x * (U ℝ (k.2 - 1)).eval y)) =
          ((U ℝ (k.1 - 1)).eval (cos (gridAngle d z.1)) * sin (gridAngle d z.1)) *
          ((U ℝ (k.2 - 1)).eval (cos (gridAngle (d - 1) z.2)) * sin (gridAngle (d - 1) z.2)) *
          ((U ℝ (k.1 - 1)).eval x * (U ℝ (k.2 - 1)).eval y) by ring]
      rw [hs, hs]

/-- The neighboring-cardinal formula and the diagonal mode formula for the
consecutive Chebyshev chamber numerator agree at every real point. -/
theorem neighborNumerator_eq_spectralNumerator (d a b : ℤ)
    (ha : 0 < a) (ha' : a < d) (hb : 0 < b) (hb' : b < d - 1)
    (hodd : (a + b) % 2 = 1) (x y : ℝ) :
    neighborNumerator d a b x y = spectralNumerator d a b x y := by
  unfold neighborNumerator spectralNumerator
  rw [mul_assoc, Finset.mul_sum]
  have expand :
      (∑ z ∈ interiorNeighbors d (d - 1) a b,
        ((d : ℝ) * ((d - 1 : ℤ) : ℝ)) *
          (nodeCardinal d z x y / (sin (gridAngle d z.1) * sin (gridAngle (d - 1) z.2)))) =
      ∑ z ∈ interiorNeighbors d (d - 1) a b,
        8 * ∑ k ∈ triangleModes d, sineMode d (d - 1) k z * modePolynomial k x y := by
    apply Finset.sum_congr rfl
    intro z hz
    have hi := (Finset.mem_filter.mp hz).2
    exact weighted_node_mode d z x y hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
  rw [expand, ← Finset.mul_sum, ← mul_assoc, mul_comm ((-1 : ℝ) ^ a) 8]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, sum_interiorNeighbors_sineMode d (d - 1) a b k ha ha' hb hb' hodd]

/-- The filtered support is exactly the even interior nodes at Manhattan
distance one, as in the neighboring-cardinal formula. -/
theorem mem_interiorNeighbors_iff (m n a b j l : ℤ) :
    (j, l) ∈ interiorNeighbors m n a b ↔
      0 < j ∧ j < m ∧ 0 < l ∧ l < n ∧ (j + l) % 2 = 0 ∧ |j - a| + |l - b| = 1 := by
  simp only [interiorNeighbors, axialNeighbors, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  by_cases hj : 0 ≤ j - a <;> by_cases hl : 0 ≤ l - b
  · rw [abs_of_nonneg hj, abs_of_nonneg hl]
    omega
  · rw [abs_of_nonneg hj, abs_of_neg (by omega : l - b < 0)]
    omega
  · rw [abs_of_neg (by omega : j - a < 0), abs_of_nonneg hl]
    omega
  · rw [abs_of_neg (by omega : j - a < 0), abs_of_neg (by omega : l - b < 0)]
    omega

/-- The mode filter imposes precisely the positive triangular index range. -/
theorem mem_triangleModes_iff (d p q : ℤ) :
    (p, q) ∈ triangleModes d ↔ 1 ≤ p ∧ 1 ≤ q ∧ p + q ≤ d - 1 := by
  simp only [triangleModes, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

end

end MarkovScattering.ChebyshevChamber
