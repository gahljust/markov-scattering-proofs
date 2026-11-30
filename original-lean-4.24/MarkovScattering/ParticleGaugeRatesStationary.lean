import MarkovScattering.ParticleGaugeRatesFock
import MarkovScattering.ParticleTrace
import Mathlib.Tactic.Linarith

namespace MarkovScattering.ParticleD5.GaugeRates

open scoped BigOperators

/-- The two spinor weights sum to (e_4). The scaled dot product gives
the diagonal Cartan term of the exchange operator. -/
theorem doublet_weights : ∀ x : DoubletState,
    (∀ j : Fin 5, twiceWeight x.1.1 j + twiceWeight (secondHalf x).1 j =
      if j = 3 then 2 else 0) ∧
    (∑ j : Fin 5, twiceWeight x.1.1 j * twiceWeight (secondHalf x).1 j) = -3 := by
  decide

private def switched (r : FullRoot) (x : Spinor) : Spinor :=
  if r.1.1.1 = 3 ∨ r.1.1.2 = 3 then x else fullReflect r x

private theorem switched_closed : ∀ (r : FullRoot) (x : DoubletState),
    (switched r x.1).1 3 = false := by
  decide

def exchange (r : FullRoot) (x : DoubletState) : DoubletState :=
  ⟨switched r x.1, switched_closed r x⟩

private theorem exchange_involution : ∀ (r : FullRoot) (x : DoubletState),
    exchange r (exchange r x) = x := by
  decide

def exchangeEquiv (r : FullRoot) : Equiv.Perm DoubletState :=
  ⟨exchange r, exchange r, exchange_involution r, exchange_involution r⟩

def exchangeCoefficient (r : FullRoot) (x : DoubletState) : ℤ :=
  fockCoefficient r true x.1 * fockCoefficient r false (secondHalf x) +
    fockCoefficient r false x.1 * fockCoefficient r true (secondHalf x)

/-- The simultaneous two-site Fock operator changes both halves to the
reflected pair whenever its coefficient is nonzero. -/
theorem simultaneous_endpoint : ∀ r x, exchangeCoefficient r x ≠ 0 →
    (fullReflect r x.1, fullReflect r (secondHalf x)) =
      ((exchange r x).1, secondHalf (exchange r x)) := by
  decide

theorem exchange_sign_gauge : ∀ (r : FullRoot) (x : DoubletState),
    exchangeCoefficient r x =
      if exchange r x = x then 0 else -gaugeSign x.1 * gaugeSign (exchange r x).1 := by
  decide

private theorem holds_count : ∀ x : DoubletState,
    (Finset.univ.filter fun r : FullRoot => exchange r x = x).card = 14 := by
  decide

theorem doublet_card : Fintype.card DoubletState = 8 := by decide

/-- Four times the signed split-Casimir exchange operator on the source's
(e_4) block, with its Cartan diagonal and Fock root coefficients. -/
def fourOmega (f : DoubletState → ℝ) (x : DoubletState) : ℝ :=
  -3 * f x + 4 * ∑ r : FullRoot, (exchangeCoefficient r x : ℝ) * f (exchange r x)

def gaugeReal (x : DoubletState) : ℝ := gaugeSign x.1

theorem gauge_square (x : DoubletState) : gaugeReal x ^ 2 = 1 := by
  unfold gaugeReal gaugeSign
  split <;> norm_num

def gaugeOmega (f : DoubletState → ℝ) (x : DoubletState) : ℝ :=
  gaugeReal x * fourOmega (fun y => gaugeReal y * f y) x

theorem gauge_defect (f : DoubletState → ℝ) (x : DoubletState) :
    gaugeOmega f x + 27 * f x = 4 * ∑ r : FullRoot, (f x - f (exchange r x)) := by
  have hfactor (r : FullRoot) :
      gaugeReal x * ((exchangeCoefficient r x : ℝ) *
        (gaugeReal (exchange r x) * f (exchange r x))) =
        (if exchange r x = x then f x else 0) - f (exchange r x) := by
    by_cases h : exchange r x = x
    · simp [exchange_sign_gauge, h]
    · simp only [exchange_sign_gauge, if_neg h, Int.cast_mul, Int.cast_neg]
      change gaugeReal x * ((-gaugeReal x * gaugeReal (exchange r x)) *
        (gaugeReal (exchange r x) * f (exchange r x))) = _
      calc
        _ = -(gaugeReal x ^ 2) * gaugeReal (exchange r x) ^ 2 * f (exchange r x) := by ring
        _ = _ := by rw [gauge_square, gauge_square]; ring
  have hholds : (∑ r : FullRoot, if exchange r x = x then f x else 0) = 14 * f x := by
    rw [← Finset.sum_filter, Finset.sum_const, holds_count]
    norm_num [nsmul_eq_mul]
  have htotal : (∑ _ : FullRoot, f x) = 20 * f x := by
    simp only [Finset.sum_const, Finset.card_univ, full_root_count, nsmul_eq_mul, Nat.cast_ofNat]
  unfold gaugeOmega fourOmega
  calc
    _ = -3 * (gaugeReal x ^ 2) * f x +
        4 * (∑ r : FullRoot, gaugeReal x * ((exchangeCoefficient r x : ℝ) *
          (gaugeReal (exchange r x) * f (exchange r x)))) + 27 * f x := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      simp only [gauge_square, hfactor, Finset.sum_sub_distrib, hholds, htotal]
      ring

/-- The signed bound state is an eigenvector at (-27/4) for the original
operator, given below in the fourfold normalization. -/
theorem bound_eigenvector (x : DoubletState) : fourOmega gaugeReal x = -27 * gaugeReal x := by
  have h := gauge_defect (fun _ => 1) x
  simp only [gaugeOmega, mul_one, sub_self, Finset.sum_const_zero, mul_zero] at h
  have hx : gaugeReal x * gaugeReal x = 1 := by rw [← pow_two, gauge_square]
  calc
    fourOmega gaugeReal x = gaugeReal x * (gaugeReal x * fourOmega gaugeReal x) := by
      rw [← mul_assoc, hx, one_mul]
    _ = -27 * gaugeReal x := by linarith [congrArg (fun y => gaugeReal x * y) h]

private theorem permutation_energy_nonneg (f : DoubletState → ℝ) (r : FullRoot) :
    0 ≤ ∑ x, f x * (f x - f (exchange r x)) := by
  have hperm : (∑ x, f (exchange r x) ^ 2) = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (exchangeEquiv r) (fun x => f x ^ 2)
  have hexpand :
      (∑ x, (f x - f (exchange r x)) ^ 2) =
        (∑ x, (2 * (f x * (f x - f (exchange r x))) + f (exchange r x) ^ 2 - f x ^ 2)) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hperm] at hexpand
  have hp : 0 ≤ ∑ x, (f x - f (exchange r x)) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  linarith

/-- The gauged Rayleigh defect is nonnegative. Combined with the eigenvector
certificate, this bounds the bottom of the exchange operator on this block. -/
theorem gauged_bottom (f : DoubletState → ℝ) :
    0 ≤ ∑ x, f x * (gaugeOmega f x + 27 * f x) := by
  have expand : (∑ x, f x * (gaugeOmega f x + 27 * f x)) =
      ∑ (x : DoubletState), ∑ r : FullRoot, 4 * (f x * (f x - f (exchange r x))) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [gauge_defect, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [expand, Finset.sum_comm]
  exact Finset.sum_nonneg fun r _ =>
    by rw [← Finset.mul_sum]; exact mul_nonneg (by norm_num) (permutation_energy_nonneg f r)

def exchangeWalk : ParticleWalk.Walk DoubletState FullRoot where
  reflection := exchangeEquiv
  involutive := exchange_involution
  rate := fun _ => 1
  nonneg := fun _ => zero_le_one
  total_pos := by
    have h : ∑ _ : FullRoot, (1 : ℝ) = 20 := by
      simp only [Finset.sum_const, Finset.card_univ, full_root_count, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    rw [h]
    norm_num

/-- The signed exchange operator in gauge coordinates is affine in the
ordinary normalized reflection kernel of the eight-state block. -/
theorem gaugeOmega_from_exchange_kernel (f : DoubletState → ℝ) (x : DoubletState) :
    gaugeOmega f x = 53 * f x - 80 * ∑ y, exchangeWalk.kernel x y * f y := by
  have h := gauge_defect f x
  have hsum (t : ℝ) : (∑ _ : FullRoot, t) = 20 * t := by
    simp only [Finset.sum_const, Finset.card_univ, full_root_count, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.sum_sub_distrib, hsum] at h
  rw [exchangeWalk.kernel_apply_eq_reflection_sum]
  change gaugeOmega f x =
    53 * f x - 80 * ((∑ r : FullRoot, 1 * f (exchange r x)) / ∑ _ : FullRoot, (1 : ℝ))
  rw [hsum 1]
  simp only [one_mul, mul_one]
  linarith

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
private theorem exchange_two_steps : ∀ x y : DoubletState,
    ∃ r s : FullRoot, exchange s (exchange r x) = y := by
  decide

theorem exchange_walk_connected (x y : DoubletState) : exchangeWalk.Communicates x y := by
  rw [exchangeWalk.communicates_iff_reaches]
  obtain ⟨r, s, rfl⟩ := exchange_two_steps x y
  have step (r : FullRoot) (z : DoubletState) : 0 < exchangeWalk.kernel z (exchange r z) :=
    (exchangeWalk.kernel_pos_iff _ _).2 ⟨r, zero_lt_one, rfl⟩
  exact exchangeWalk.reaches_append (exchangeWalk.reaches_append (exchangeWalk.reaches_self x)
    (step r x)) (step s (exchange r x))

/-- Every bottom eigenvector is proportional to the signed gauge vector. -/
theorem bottom_eigenspace (f : DoubletState → ℝ)
    (eig : ∀ x, fourOmega f x = -27 * f x) :
    ∃ c : ℝ, ∀ x, f x = c * gaugeReal x := by
  let u (x : DoubletState) := gaugeReal x * f x
  have inv (x : DoubletState) : gaugeReal x * u x = f x := by
    unfold u
    rw [← mul_assoc, ← pow_two, gauge_square, one_mul]
  have harmonic (x : DoubletState) : ∑ y, exchangeWalk.kernel x y * u y = u x := by
    have h := gaugeOmega_from_exchange_kernel u x
    unfold gaugeOmega at h
    rw [show (fun y => gaugeReal y * u y) = f from funext inv, eig] at h
    change gaugeReal x * (-27 * f x) =
      53 * (gaugeReal x * f x) - 80 * ∑ y, exchangeWalk.kernel x y * u y at h
    change _ = gaugeReal x * f x
    linarith
  let x₀ : DoubletState := ⟨neutralPartner, by decide⟩
  have hu (x : DoubletState) : u x = u x₀ :=
    (exchangeWalk.harmonic_iff_orbit_constant u).1 harmonic x₀ x
      ((exchangeWalk.communicates_iff_orbit _ _).1 (exchange_walk_connected x₀ x))
  refine ⟨u x₀, fun x => ?_⟩
  rw [← inv x, hu, mul_comm]

end MarkovScattering.ParticleD5.GaugeRates
