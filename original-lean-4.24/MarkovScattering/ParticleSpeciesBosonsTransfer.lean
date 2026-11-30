import MarkovScattering.ParticleSpeciesBosonsPolarization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A positive finite register realizing the quadratic pole data
of the common radial-vacuum response. This realizes time correlations of the
polarization coordinates, rather than the local interacting gauge theory. -/

namespace MarkovScattering.ParticleSpecies.Bosons
noncomputable section
open Matrix
open scoped BigOperators

/-- The decaying root of rho + rho⁻¹ = 2 + η, in rationalized form. -/
def poleRatio (η : ℝ) : ℝ := 2 / (2+η+Real.sqrt (η*(η+4)))

theorem poleRatio_bounds {η : ℝ} (hη : 0 < η) : 0 < poleRatio η ∧ poleRatio η < 1 := by
  have hs := Real.sqrt_nonneg (η*(η+4))
  unfold poleRatio
  constructor
  · exact div_pos (by norm_num) (by linarith)
  · exact (div_lt_one (by linarith)).2 (by linarith)

theorem poleRatio_equation {η : ℝ} (hη : 0 < η) :
    poleRatio η + (poleRatio η)⁻¹ = 2+η := by
  let s := Real.sqrt (η*(η+4))
  have hs : s^2 = η*(η+4) := Real.sq_sqrt (by positivity)
  have hN : 0 < 2+η+s := by dsimp [s]; positivity
  change 2/(2+η+s) + (2/(2+η+s))⁻¹ = 2+η
  rw [inv_div]
  field_simp [hN.ne']
  nlinarith only [hs]

def bitTransfer (ρ : ℝ) (x y : Bool) : ℝ :=
  if x=y then (1+ρ)/2 else (1-ρ)/2

def signRead (x : Bool) : ℝ := if x then -1 else 1

private theorem bit_pos {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (x y : Bool) :
    0 < bitTransfer ρ x y := by
  unfold bitTransfer
  split <;> linarith

private theorem bit_sum (ρ : ℝ) (x : Bool) : ∑ y, bitTransfer ρ x y = 1 := by
  cases x <;> simp [Fintype.univ_bool, bitTransfer] <;> ring

private theorem bit_gain (ρ : ℝ) (x : Bool) :
    ∑ y, bitTransfer ρ x y * signRead y = ρ*signRead x := by
  cases x <;> simp [Fintype.univ_bool, bitTransfer, signRead] <;> ring

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- One positive product transfer on all polarization registers. -/
def poleBundle (ρ : J → ℝ) (x y : J → Bool) : ℝ :=
  ∏ j, bitTransfer (ρ j) (x j) (y j)

private theorem sum_separate (f : J → Bool → ℝ) :
    (∑ y : J → Bool, ∏ j, f j (y j)) = ∏ j, ∑ y, f j y := by
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset Bool)) f).symm

omit [DecidableEq J] in
theorem bundle_positive (ρ : J → ℝ) (h₀ : ∀ j, 0 < ρ j) (h₁ : ∀ j, ρ j < 1) (x y : J → Bool) :
    0 < poleBundle ρ x y :=
  Finset.prod_pos (fun j _ => bit_pos (h₀ j) (h₁ j) _ _)

theorem bundle_row_sum (ρ : J → ℝ) (x : J → Bool) : ∑ y, poleBundle ρ x y = 1 := by
  unfold poleBundle
  rw [sum_separate]
  simp only [bit_sum, Finset.prod_const_one]

omit [DecidableEq J] in
theorem bundle_symmetric (ρ : J → ℝ) (x y : J → Bool) : poleBundle ρ x y = poleBundle ρ y x := by
  apply Finset.prod_congr rfl
  intro j _
  simp [bitTransfer, eq_comm]

/-- Every selected coordinate gives its own exact pole on this same matrix. -/
theorem bundle_signed_eigenvalue (ρ : J → ℝ) (x : J → Bool) (j : J) :
    (∑ y, poleBundle ρ x y * signRead (y j)) = ρ j * signRead (x j) := by
  let f (i : J) (b : Bool) :=
    bitTransfer (ρ i) (x i) b * (if i=j then signRead b else 1)
  calc
    _ = ∑ y : J → Bool, ∏ i, f i (y i) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq', poleBundle]
    _ = ∏ i, ∑ b, f i b := sum_separate f
    _ = _ := by
      simp only [f]
      have h (i : J) :
          (∑ b, bitTransfer (ρ i) (x i) b * (if i=j then signRead b else 1)) =
            if i=j then ρ i * signRead (x i) else 1 := by
        by_cases he : i=j
        · simp only [if_pos he, bit_gain]
        · simp only [if_neg he, mul_one, bit_sum]
      simp_rw [h]
      simp only [Fintype.prod_ite_eq']


def poleMatrix (ρ : J → ℝ) : Matrix (J → Bool) (J → Bool) ℝ := Matrix.of (poleBundle ρ)

theorem signed_lag (ρ : J → ℝ) (j : J) (n : ℕ) :
    poleMatrix ρ ^ n *ᵥ (fun x => signRead (x j)) =
      (ρ j)^n • (fun x => signRead (x j)) := by
  have h : poleMatrix ρ *ᵥ (fun x => signRead (x j)) = ρ j • (fun x => signRead (x j)) := by
    funext x
    exact bundle_signed_eigenvalue ρ x j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm (ρ j)]

/-- Uniform stationary autocorrelations are exactly rho to the time lag on
the calibrated register, without needing a long-time or continuum limit. -/
theorem signed_uniform_correlation (ρ : J → ℝ) (j : J) (n : ℕ) :
    (∑ x : J → Bool, (Fintype.card (J → Bool) : ℝ)⁻¹ * signRead (x j) *
      (poleMatrix ρ ^ n *ᵥ (fun y => signRead (y j))) x) = (ρ j)^n := by
  rw [signed_lag]
  have hs (b : Bool) : signRead b * signRead b = 1 := by cases b <;> norm_num [signRead]
  have hc : (Fintype.card (J → Bool) : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ _ : J → Bool, (Fintype.card (J → Bool) : ℝ)⁻¹ * (ρ j)^n := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        _ = ((Fintype.card (J → Bool) : ℝ)⁻¹ * (ρ j)^n) *
            (signRead (x j) * signRead (x j)) := by ring
        _ = _ := by rw [hs, mul_one]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      rw [mul_inv_cancel₀ hc, one_mul]

/-- Add an independent neutral singlet while retaining the actual gauge and
radial observations on the other registers. -/
def extraSingletTransfer (ρ : J → ℝ) (σ : ℝ) (x y : (J → Bool) × Bool) : ℝ :=
  poleBundle ρ x.1 y.1 * bitTransfer σ x.2 y.2

omit [DecidableEq J] in
theorem extra_singlet_alias (ρ : J → ℝ) (σ : ℝ) (x : (J → Bool) × Bool) (y : J → Bool) :
    (∑ s, extraSingletTransfer ρ σ x (y,s)) = poleBundle ρ x.1 y := by
  simp only [extraSingletTransfer, ← Finset.mul_sum, bit_sum, mul_one]

theorem extra_singlet_is_visible (ρ : J → ℝ) (σ : ℝ) (x : (J → Bool) × Bool) :
    (∑ y, extraSingletTransfer ρ σ x y * signRead y.2) = σ * signRead x.2 := by
  rw [Fintype.sum_prod_type]
  simp only [extraSingletTransfer, mul_assoc, ← Finset.mul_sum, bit_gain, ← Finset.sum_mul,
    bundle_row_sum, one_mul]


theorem uniform_sign_sum (j : J) : (∑ x : J → Bool, signRead (x j)) = 0 := by
  let f (i : J) (b : Bool) := if i=j then signRead b else 1
  calc
    _ = ∑ x : J → Bool, ∏ i, f i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [f, Fintype.prod_ite_eq']
    _ = ∏ i, ∑ b, f i b := sum_separate f
    _ = _ := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      norm_num [f, signRead, Fintype.univ_bool]


theorem bundle_uniform_stationary (ρ : J → ℝ) (y : J → Bool) :
    (∑ x, (Fintype.card (J → Bool) : ℝ)⁻¹ * poleBundle ρ x y) =
      (Fintype.card (J → Bool) : ℝ)⁻¹ := by
  simp_rw [bundle_symmetric ρ _ y]
  rw [← Finset.mul_sum, bundle_row_sum, mul_one]

/-- Distinct registers are orthogonal observables in the same stationary
measure even if their pole ratios coincide. -/
theorem signed_cross_correlation (ρ : J → ℝ) (i j : J) (n : ℕ) :
    (∑ x : J → Bool, (Fintype.card (J → Bool) : ℝ)⁻¹ * signRead (x i) *
      (poleMatrix ρ ^ n *ᵥ (fun y => signRead (y j))) x) =
      if i=j then (ρ j)^n else 0 := by
  by_cases he : i=j
  · subst i
    rw [if_pos rfl, signed_uniform_correlation]
  rw [if_neg he, signed_lag]
  let f (k : J) (b : Bool) :=
    (if k=i then signRead b else 1) * (if k=j then signRead b else 1)
  have hz : (∑ x : J → Bool, signRead (x i) * signRead (x j)) = 0 := by
    calc
      _ = ∑ x : J → Bool, ∏ k, f k (x k) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
      _ = ∏ k, ∑ b, f k b := sum_separate f
      _ = _ := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        norm_num [f, signRead, Fintype.univ_bool, he]
  calc
    _ = ∑ x : J → Bool,
        ((Fintype.card (J → Bool) : ℝ)⁻¹ * (ρ j)^n) * (signRead (x i) * signRead (x j)) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [← Finset.mul_sum, hz, mul_zero]

/-- The nine massless gauge directions, with two transverse components each. -/
abbrev MasslessGaugeMode := (Fin 8 ⊕ Unit) × Fin 2

/-- The two W directions and one Z direction, with three components each. -/
abbrev MassiveGaugeMode := (Fin 2 ⊕ Unit) × Fin 3

abbrev QuadraticMode := MasslessGaugeMode ⊕ (MassiveGaugeMode ⊕ Unit)

theorem quadratic_mode_counts :
    Fintype.card MasslessGaugeMode = 18 ∧ Fintype.card MassiveGaugeMode = 9 ∧
      Fintype.card QuadraticMode = 28 := by decide

def quadraticMass (g gp r coupling : ℝ) : QuadraticMode → ℝ
  | .inl _ => 0
  | .inr (.inl (.inl _,_)) => chargedMassSq g r
  | .inr (.inl (.inr _,_)) => neutralMassSq g gp r
  | .inr (.inr _) => radialMassSq coupling r

theorem quadratic_mass_nonneg (g gp r : ℝ) {coupling : ℝ} (h : 0 ≤ coupling)
    (i : QuadraticMode) : 0 ≤ quadraticMass g gp r coupling i := by
  rcases i with _ | ⟨(_|_),_⟩ | _ <;>
    simp only [quadraticMass, chargedMassSq, neutralMassSq, radialMassSq] <;> positivity

/-- A single finite positive Markov transfer whose coordinate poles read
the quadratic gauge and radial response at nonzero spatial momentum. -/
def vacuumTransfer (g gp r coupling δ momentumSq : ℝ)
    (x y : QuadraticMode → Bool) : ℝ :=
  poleBundle (fun i => poleRatio (δ^2*(momentumSq+quadraticMass g gp r coupling i))) x y

theorem vacuum_transfer_observed (g gp r : ℝ) {coupling δ momentumSq : ℝ}
    (hCoupling : 0 ≤ coupling) (hδ : 0 < δ) (hk : 0 < momentumSq)
    (x y : QuadraticMode → Bool) (j : QuadraticMode) :
    let η := δ^2*(momentumSq+quadraticMass g gp r coupling j)
    let ρ := poleRatio η
    0 < vacuumTransfer g gp r coupling δ momentumSq x y ∧
      (∑ z, vacuumTransfer g gp r coupling δ momentumSq x z) = 1 ∧
      vacuumTransfer g gp r coupling δ momentumSq x y =
        vacuumTransfer g gp r coupling δ momentumSq y x ∧
      (∑ z, vacuumTransfer g gp r coupling δ momentumSq x z * signRead (z j)) =
        ρ*signRead (x j) ∧ ρ+ρ⁻¹ = 2+η := by
  have h (i : QuadraticMode) : 0 < δ^2*(momentumSq+quadraticMass g gp r coupling i) :=
    mul_pos (sq_pos_of_pos hδ) (add_pos_of_pos_of_nonneg hk (quadratic_mass_nonneg g gp r hCoupling i))
  exact ⟨bundle_positive _ (fun i => (poleRatio_bounds (h i)).1)
      (fun i => (poleRatio_bounds (h i)).2) x y,
    bundle_row_sum _ x, bundle_symmetric _ x y, bundle_signed_eigenvalue _ x j,
    poleRatio_equation (h j)⟩


/-- With calibrated time spacing and spatial virtuality, the signed pole
ratio recovers the associated gauge/radial mass-squared. -/
theorem pole_reads_quadratic_mass (g gp r : ℝ) {coupling δ momentumSq : ℝ}
    (hCoupling : 0 ≤ coupling) (hδ : 0 < δ) (hk : 0 < momentumSq) (i : QuadraticMode) :
    let ρ := poleRatio (δ^2*(momentumSq+quadraticMass g gp r coupling i))
    (ρ+ρ⁻¹-2)/δ^2 - momentumSq = quadraticMass g gp r coupling i := by
  dsimp only
  rw [poleRatio_equation (mul_pos (sq_pos_of_pos hδ)
    (add_pos_of_pos_of_nonneg hk (quadratic_mass_nonneg g gp r hCoupling i)))]
  field_simp [hδ.ne']
  ring


/-- The radial readout on the same regulator has a calibrated displacement
on the radial register. Its uniform mean gives the vacuum norm. -/
def vacuumRadiusRead (r ε : ℝ) (x : QuadraticMode → Bool) : ℝ :=
  r + ε*signRead (x (.inr (.inr ())))

theorem vacuum_radius_positive {r ε : ℝ} (hε : 0 ≤ ε) (h : ε < r)
    (x : QuadraticMode → Bool) : 0 < vacuumRadiusRead r ε x := by
  unfold vacuumRadiusRead signRead
  split <;> linarith

theorem vacuum_radius_mean (r ε : ℝ) :
    (∑ x : QuadraticMode → Bool, (Fintype.card (QuadraticMode → Bool) : ℝ)⁻¹ *
      vacuumRadiusRead r ε x) = r := by
  let j : QuadraticMode := .inr (.inr ())
  let c : ℝ := (Fintype.card (QuadraticMode → Bool) : ℝ)⁻¹
  change (∑ x : QuadraticMode → Bool, c*(r+ε*signRead (x j))) = r
  simp_rw [mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, uniform_sign_sum j, mul_zero, add_zero]
  have hc : (Fintype.card (QuadraticMode → Bool) : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [c]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end
end MarkovScattering.ParticleSpecies.Bosons
