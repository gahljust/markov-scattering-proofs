import MarkovScattering.GraphMomentumContinuum
import MarkovScattering.ZeroOneHull

/-! The massive nearest-neighbour lattice propagator from a fixed positive
walk. Each surviving step reports an axis and sign. Killing gives the mass
parameter; a Fourier observation records the displacement. -/

namespace MarkovScattering.GraphMomentum.Lattice
noncomputable section
open AddCircle
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
variable {D : Type*} [Fintype D]

abbrev State (D : Type*) := Option (D × Bool)

def scale (D : Type*) [Fintype D] (μ : ℝ) := μ + 2 * (Fintype.card D : ℝ)

theorem scale_pos {μ : ℝ} (hμ : 0 < μ) : 0 < scale D μ := by unfold scale; positivity

/-- From any live state each signed direction has the same probability.
The cemetery is absorbing. -/
def kernel (μ : ℝ) : State D → State D → ℝ
  | none, none => 1
  | none, some _ => 0
  | some _, none => μ / scale D μ
  | some _, some _ => 1 / scale D μ

theorem stochastic {μ : ℝ} (hμ : 0 < μ) : kernel (D := D) μ ∈ ZeroOneHull.rowStochastic _ _ := by
  have hZ := scale_pos (D := D) hμ
  constructor
  · intro s t
    cases s <;> cases t <;> simp only [kernel] <;> positivity
  · intro s
    cases s with
    | none => simp [Fintype.sum_option,kernel]
    | some s =>
      simp [Fintype.sum_option,kernel]
      field_simp [hZ.ne']
      unfold scale
      ring

/-- The two phase readings are conjugates because the displacement changes sign. -/
def phase (p : UnitAddTorus D) (q : D × Bool) : ℂ :=
  if q.2 then fourier 1 (p q.1) else conj (fourier 1 (p q.1))

def signal (μ : ℝ) (p : UnitAddTorus D) : ℕ → State D → ℂ
  | 0, none => 0
  | 0, some _ => 1
  | k+1, s => ∑ t, (kernel μ s t : ℂ) *
      (match t with | none => 0 | some q => phase p q) * signal μ p k t

def response (μ : ℝ) (p : UnitAddTorus D) : ℂ :=
  ((∑ j : D, 2 * (fourier 1 (p j)).re : ℝ) : ℂ) / (scale D μ : ℂ)

theorem signal_eq (μ : ℝ) (p : UnitAddTorus D) (k : ℕ) (q : D × Bool) :
    signal μ p k (some q) = response μ p ^ k := by
  induction k generalizing q with
  | zero => simp [signal]
  | succ k ih =>
    simp only [signal,Fintype.sum_option,kernel,mul_zero,zero_mul,zero_add,ih,
      ← Finset.sum_mul,pow_succ']
    congr 1
    unfold response
    rw [← Finset.mul_sum,Fintype.sum_prod_type]
    have hj (i : D) : ∑ b : Bool, phase p (i,b) = ((2*(fourier 1 (p i)).re : ℝ) : ℂ) := by
      simp [phase,Complex.add_conj]
    simp_rw [hj]
    rw [Complex.ofReal_sum]
    push_cast
    ring

private theorem abs_re (x : UnitAddCircle) : |(fourier 1 x).re| ≤ 1 := by
  simpa [fourier_apply] using Complex.abs_re_le_norm (fourier 1 x)

theorem response_contracts {μ : ℝ} (hμ : 0 < μ) (p : UnitAddTorus D) : ‖response μ p‖ < 1 := by
  unfold response
  rw [norm_div,Complex.norm_real,Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (scale_pos hμ),div_lt_one (scale_pos hμ)]
  calc
    |∑ j, 2 * (fourier 1 (p j)).re| ≤ ∑ j, |2*(fourier 1 (p j)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : D, (2:ℝ) := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_re (p j)])
    _ < _ := by simp [scale]; linarith

/-- The Fourier symbol of the positive nearest-neighbour lattice Laplacian. -/
def symbol (p : UnitAddTorus D) : ℝ := ∑ j, (2 - 2 * (fourier 1 (p j)).re)

theorem symbol_nonneg (p : UnitAddTorus D) : 0 ≤ symbol p := by
  apply Finset.sum_nonneg
  intro j _
  linarith [(abs_le.mp (abs_re (p j))).2]

def propagator (μ : ℝ) (hμ : 0 < μ) : C(UnitAddTorus D,ℂ) where
  toFun p := (((μ+symbol p : ℝ) : ℂ))⁻¹
  continuous_toFun := by
    apply Continuous.inv₀
    · apply Complex.continuous_ofReal.comp
      apply continuous_const.add
      unfold symbol
      fun_prop
    · intro p
      exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hμ (symbol_nonneg p)).ne'

/-- Summing the true weighted path measurements over all surviving path
lengths, and dividing by the known one-step scale, gives the propagator. -/
theorem measured_propagator {μ : ℝ} (hμ : 0 < μ) (p : UnitAddTorus D) (q : D × Bool) :
    (∑' k, signal μ p k (some q)) / (scale D μ : ℂ) = propagator μ hμ p := by
  simp_rw [signal_eq]
  rw [tsum_geometric_of_norm_lt_one (response_contracts hμ p)]
  let A := ∑ j : D, 2*(fourier 1 (p j)).re
  have hA : μ+symbol p = scale D μ-A := by
    simp only [symbol,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,scale,A]
    ring
  have hZ : (scale D μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos hμ).ne'
  change (1-(A : ℂ)/(scale D μ : ℂ))⁻¹/(scale D μ : ℂ) = ((μ+symbol p : ℝ) : ℂ)⁻¹
  rw [hA,Complex.ofReal_sub,← div_self hZ,← sub_div,inv_div]
  field_simp [hZ]

/-- The mass-squared parameter is recovered from the killing probability
with the direction count known. -/
theorem recover_mass [Nonempty D] {μ : ℝ} (hμ : 0 < μ) (q : D × Bool) :
    let ρ := kernel μ (some q) none
    μ = 2*(Fintype.card D : ℝ)*ρ/(1-ρ) := by
  dsimp only [kernel]
  have hc : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hZ := scale_pos (D := D) hμ
  have hρ : 0 < 1-μ/scale D μ := by
    rw [sub_pos,div_lt_one hZ]
    unfold scale
    linarith
  apply (eq_div_iff hρ.ne').mpr
  field_simp [hZ.ne']
  unfold scale
  ring

end
end MarkovScattering.GraphMomentum.Lattice
