import MarkovScattering.MollerChain
import MarkovScattering.MollerSpinors

/-!
# The emission factor of one-photon emission

For a massless line from leg `a` to leg `b` that emits a photon `k`, the emission factor is
the ratio of pairings `S_ab = ε(a,b) / (2 ε(a,k) ε(b,k))` of the three two-spinors.  This
file proves four things.

* Its squared modulus is `s_ab / (s_ak s_bk)`, with `s_xy = 2 p_x · p_y`.
* With the shell defects `y₁ = (p_a - k)²`, `y₂ = (p_b + k)²` and the momentum transfer
  `q = p_a - p_b - k`, the square equals `q²/(y₁ y₂) - (1/y₁ + 1/y₂)`: an instantaneous term
  minus the two-trace difference of the chain with rates `y₁, y₂`.  The rates satisfy
  `y₁ < 0 < y₂`.
* For rates of opposite sign (with `y₁ + y₂ ≠ 0`) the three-state kernel `Q y₁ y₂` has a
  negative entry, and `T y₁ y₂ < 1`, so it is not a probability chain.
* The emission factor is a difference `f(a) - f(b)` of one function of a single leg, for any
  reference leg `r`; hence the total factor of two lines does not depend on how the four
  electron legs are paired into lines, nor on `r`.

The five-leg amplitude, the product of the Møller amplitude and this factor, is not treated.
-/

namespace MarkovScattering.EikonalEmission

open MarkovScattering.MollerSpinors MarkovScattering.MollerChain

/-! ### Algebra in the invariants -/

/-- CE16, the identity behind the decomposition: with `y₁ = -s_ak`, `y₂ = s_bk` and
`q² = y₁ + y₂ - s_ab`, the ratio `s_ab/(s_ak s_bk)` equals
`q²/(y₁ y₂) - (1/y₁ + 1/y₂)`. -/
theorem decomposition_invariants (sab sak sbk : ℝ) (hak : sak ≠ 0) (hbk : sbk ≠ 0) :
    sab / (sak * sbk) =
      ((-sak + sbk - sab) / ((-sak) * sbk)) - (1 / (-sak) + 1 / sbk) := by
  field_simp
  ring

/-- Quoted, not derived: the two-trace difference per unit clock of the chain with rates
`y₁, y₂` is `1/y₁ + 1/y₂`; it is related to the chain's `T` by `T - 1 = (y₁ + y₂)(1/y₁ + 1/y₂)`. -/
noncomputable def traceDifference (y₁ y₂ : ℝ) : ℝ := 1 / y₁ + 1 / y₂

/-- `T - 1 = C (1/y₁ + 1/y₂)` for `C = y₁ + y₂`, from the definition of `T`. -/
theorem T_sub_one_eq_traceDifference (y₁ y₂ : ℝ) (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) :
    T y₁ y₂ - 1 = (y₁ + y₂) * traceDifference y₁ y₂ := by
  unfold T traceDifference
  field_simp
  ring

/-! ### Pairings -/

/-- The emission factor `S_ab` of a photon `k` between legs `a` and `b`, as a ratio of
pairings; the factor `1/2` normalises its square to `s_ab/(s_ak s_bk)`. -/
noncomputable def emissionFactor (a b k : Spinor) : ℂ :=
  (1 / 2) * eps a b / (eps a k * eps b k)

/-- CE16: `|S_ab|² = s_ab / (s_ak s_bk)`. -/
theorem normSq_emissionFactor (a b k : Spinor) (hak : eps a k ≠ 0) (hbk : eps b k ≠ 0) :
    Complex.normSq (emissionFactor a b k) =
      mandS a b / (mandS a k * mandS b k) := by
  have h1 : Complex.normSq (eps a k) ≠ 0 := (Complex.normSq_pos.2 hak).ne'
  have h2 : Complex.normSq (eps b k) ≠ 0 := (Complex.normSq_pos.2 hbk).ne'
  unfold emissionFactor
  rw [mandS_eq, mandS_eq, mandS_eq]
  have h12 : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
    rw [Complex.normSq_div]; simp [Complex.normSq_apply]; norm_num
  rw [mul_div_assoc, map_mul, h12, map_div₀, map_mul]
  field_simp

/-- The shell defect of the incoming end, `y₁ = (p_a - k)²`. -/
noncomputable def shellIn (a k : Spinor) : ℝ := mink (p a - p k) (p a - p k)

/-- The shell defect of the outgoing end, `y₂ = (p_b + k)²`. -/
noncomputable def shellOut (b k : Spinor) : ℝ := mink (p b + p k) (p b + p k)

/-- The squared momentum transfer `q² = (p_a - p_b - k)²`. -/
noncomputable def transferSq (a b k : Spinor) : ℝ :=
  mink (p a - p b - p k) (p a - p b - p k)

/-- CE16: `y₁ = -s_ak`. -/
theorem shellIn_eq (a k : Spinor) : shellIn a k = -mandS a k := by
  have h1 := p_null a
  have h2 := p_null k
  unfold shellIn mandS
  simp only [mink, Pi.sub_apply] at *
  linear_combination h1 + h2

/-- CE16: `y₂ = s_bk`. -/
theorem shellOut_eq (b k : Spinor) : shellOut b k = mandS b k := by
  have h1 := p_null b
  have h2 := p_null k
  unfold shellOut mandS
  simp only [mink, Pi.add_apply] at *
  linear_combination h1 + h2

/-- CE16: `q² = s_bk - s_ak - s_ab`. -/
theorem transferSq_eq (a b k : Spinor) :
    transferSq a b k = mandS b k - mandS a k - mandS a b := by
  have h1 := p_null a
  have h2 := p_null b
  have h3 := p_null k
  unfold transferSq mandS
  simp only [mink, Pi.sub_apply] at *
  linear_combination h1 + h2 + h3

/-- CE16: `s_ab = y₁ + y₂ - q²`. -/
theorem mandS_eq_shell (a b k : Spinor) :
    mandS a b = shellIn a k + shellOut b k - transferSq a b k := by
  rw [shellIn_eq, shellOut_eq, transferSq_eq]; ring

/-- CE16, the decomposition: `|S_ab|² = q²/(y₁ y₂) - (1/y₁ + 1/y₂)`, an instantaneous term
minus the two-trace difference of the two attachments. -/
theorem normSq_emissionFactor_decomposition (a b k : Spinor)
    (hak : eps a k ≠ 0) (hbk : eps b k ≠ 0) :
    Complex.normSq (emissionFactor a b k) =
      transferSq a b k / (shellIn a k * shellOut b k)
        - traceDifference (shellIn a k) (shellOut b k) := by
  have h1 : mandS a k ≠ 0 := by
    rw [mandS_eq]; exact mul_ne_zero (by norm_num) (Complex.normSq_pos.2 hak).ne'
  have h2 : mandS b k ≠ 0 := by
    rw [mandS_eq]; exact mul_ne_zero (by norm_num) (Complex.normSq_pos.2 hbk).ne'
  rw [normSq_emissionFactor a b k hak hbk, shellIn_eq, shellOut_eq, transferSq_eq]
  unfold traceDifference
  have := decomposition_invariants (mandS a b) (mandS a k) (mandS b k) h1 h2
  rw [this]
  congr 2
  ring

/-- CE16: the two attachments have rates of opposite sign, `y₁ < 0 < y₂`. -/
theorem shell_signs (a k b : Spinor) (hak : eps a k ≠ 0) (hbk : eps b k ≠ 0) :
    shellIn a k < 0 ∧ 0 < shellOut b k := by
  rw [shellIn_eq, shellOut_eq]
  have h1 : 0 < mandS a k := by
    rw [mandS_eq]; exact mul_pos (by norm_num) (Complex.normSq_pos.2 hak)
  have h2 : 0 < mandS b k := by
    rw [mandS_eq]; exact mul_pos (by norm_num) (Complex.normSq_pos.2 hbk)
  exact ⟨by linarith, h2⟩

/-! ### The chain -/

/-- CE16: with rates of opposite sign and `y₁ + y₂ ≠ 0` the three-state kernel has a negative
entry, so real emission is not a probability chain (by `MollerChain.nonneg_iff`). -/
theorem not_probability_of_opposite_signs (y₁ y₂ : ℝ) (h : y₁ + y₂ ≠ 0) (hy₁ : y₁ < 0)
    (hy₂ : 0 < y₂) : ¬ ∀ x y, 0 ≤ Q y₁ y₂ x y := by
  rw [nonneg_iff y₁ y₂ h]
  nlinarith

/-- For the emission rates, the kernel `Q (y₁) (y₂)` is not a probability chain whenever
`y₁ + y₂ ≠ 0`. -/
theorem emission_not_probability (a b k : Spinor) (hak : eps a k ≠ 0) (hbk : eps b k ≠ 0)
    (h : shellIn a k + shellOut b k ≠ 0) :
    ¬ ∀ x y, 0 ≤ Q (shellIn a k) (shellOut b k) x y := by
  obtain ⟨h1, h2⟩ := shell_signs a k b hak hbk
  exact not_probability_of_opposite_signs _ _ h h1 h2

/-- With rates of opposite sign the normalising constant `T` is below one, so `T - 1` is not a
return odds. -/
theorem T_lt_one_of_opposite_signs (y₁ y₂ : ℝ) (hy₁ : y₁ < 0) (hy₂ : 0 < y₂)
    (h : y₁ + y₂ ≠ 0) : T y₁ y₂ < 1 := by
  unfold T
  have hp : y₁ * y₂ < 0 := by nlinarith
  have : (y₁ + y₂) ^ 2 / (y₁ * y₂) < 0 :=
    div_neg_of_pos_of_neg (by positivity) hp
  linarith

/-! ### Independence of the pairing into lines -/

/-- The eikonal ratio `f(p) = ε(p,r) / (ε(r,k) ε(p,k))` of a leg `p` with reference leg `r`. -/
noncomputable def eikonal (r k p : Spinor) : ℂ := eps p r / (eps r k * eps p k)

/-- CE15: `ε(a,b)/(ε(a,k) ε(b,k)) = f(a) - f(b)`, for every reference leg `r`
(Schouten identity). -/
theorem pairing_ratio_eq_eikonal_sub (a b k r : Spinor) (hrk : eps r k ≠ 0)
    (hak : eps a k ≠ 0) (hbk : eps b k ≠ 0) :
    eps a b / (eps a k * eps b k) = eikonal r k a - eikonal r k b := by
  unfold eikonal
  field_simp
  simp only [eps]
  ring

/-- CE15: the total factor `f(1) + f(2) - f(3) - f(4)` equals the sum over the lines
`(1 → 3), (2 → 4)`. -/
theorem total_eq_lines_13_24 (p₁ p₂ p₃ p₄ k r : Spinor) (hrk : eps r k ≠ 0)
    (h1 : eps p₁ k ≠ 0) (h2 : eps p₂ k ≠ 0) (h3 : eps p₃ k ≠ 0) (h4 : eps p₄ k ≠ 0) :
    eikonal r k p₁ + eikonal r k p₂ - eikonal r k p₃ - eikonal r k p₄ =
      eps p₁ p₃ / (eps p₁ k * eps p₃ k) + eps p₂ p₄ / (eps p₂ k * eps p₄ k) := by
  rw [pairing_ratio_eq_eikonal_sub p₁ p₃ k r hrk h1 h3,
    pairing_ratio_eq_eikonal_sub p₂ p₄ k r hrk h2 h4]
  ring

/-- CE15: the same total equals the sum over the lines `(1 → 4), (2 → 3)`. -/
theorem total_eq_lines_14_23 (p₁ p₂ p₃ p₄ k r : Spinor) (hrk : eps r k ≠ 0)
    (h1 : eps p₁ k ≠ 0) (h2 : eps p₂ k ≠ 0) (h3 : eps p₃ k ≠ 0) (h4 : eps p₄ k ≠ 0) :
    eikonal r k p₁ + eikonal r k p₂ - eikonal r k p₃ - eikonal r k p₄ =
      eps p₁ p₄ / (eps p₁ k * eps p₄ k) + eps p₂ p₃ / (eps p₂ k * eps p₃ k) := by
  rw [pairing_ratio_eq_eikonal_sub p₁ p₄ k r hrk h1 h4,
    pairing_ratio_eq_eikonal_sub p₂ p₃ k r hrk h2 h3]
  ring

/-- CE15: the total emission factor does not depend on how the legs are paired into lines. -/
theorem lines_13_24_eq_lines_14_23 (p₁ p₂ p₃ p₄ k : Spinor)
    (h1 : eps p₁ k ≠ 0) (h2 : eps p₂ k ≠ 0) (h3 : eps p₃ k ≠ 0) (h4 : eps p₄ k ≠ 0) :
    eps p₁ p₃ / (eps p₁ k * eps p₃ k) + eps p₂ p₄ / (eps p₂ k * eps p₄ k) =
      eps p₁ p₄ / (eps p₁ k * eps p₄ k) + eps p₂ p₃ / (eps p₂ k * eps p₃ k) := by
  -- take the reference leg to be `p₁`, which is allowed when it pairs nontrivially with `k`
  rw [← total_eq_lines_13_24 p₁ p₂ p₃ p₄ k p₁ h1 h1 h2 h3 h4,
    ← total_eq_lines_14_23 p₁ p₂ p₃ p₄ k p₁ h1 h1 h2 h3 h4]

end MarkovScattering.EikonalEmission
