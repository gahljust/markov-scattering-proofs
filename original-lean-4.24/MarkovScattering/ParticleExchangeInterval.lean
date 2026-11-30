import MarkovScattering.FourLegBridge
import MarkovScattering.WordCanonicalForm
import MarkovScattering.ParticleExchangeReadout

/-! The transverse scalar transfer, the normalized actual three-state
return, and the canonical unit-residue interval coefficient agree after
the explicit change of scale. The time and space frequencies are real. -/
namespace MarkovScattering.ParticleExchange

open scoped BigOperators
open ParticlePhoton FiniteReturn
open WordGeometry FourLegBridge WordCanonicalForm

noncomputable section

def intervalSlack (ν ω : ℝ) : Fin 2 → ℝ :=
  channelCoordinates (ν-ω) (ν+ω)

def intervalDatum (ν : ℝ) : Finset (Fin 2) → ℝ := fun _ => 2*ν

/-- Use y₁ = ν+ω as the positive affine coordinate, so dy₁ = dω. -/
def exchangeAnchors : Anchors 2 :=
  ⟨{1},1,0,by simp,by decide⟩

theorem exchange_interval_chart (ν ω : ℝ) (hω : |ω| < ν) :
    intervalSlack ν ω ∈ slice (intervalDatum ν) ∧
      InInterior (intervalDatum ν) (intervalSlack ν ω) ∧
      ∀ a b, affineKernel (intervalDatum ν) (intervalSlack ν ω) (word a) (word b) =
        MollerChain.Q (ν-ω) (ν+ω) a b := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hω
  have h := physical_affine_chart (2*ν) (-(ν-ω)) (-(ν+ω))
    (by ring) (by linarith) (by linarith)
  simpa [intervalSlack, intervalDatum] using h

theorem exchange_interval_coordinate (ν ω : ℝ) :
    project exchangeAnchors (intervalSlack ν ω) (.inl ()) = ν+ω := by
  norm_num [project, exchangeAnchors, intervalSlack, channelCoordinates]

theorem exchange_interval_coordinate_deriv (ν ω : ℝ) :
    HasDerivAt (fun x => project exchangeAnchors (intervalSlack ν x) (.inl ())) 1 ω := by
  simp only [exchange_interval_coordinate]
  simpa using (hasDerivAt_id ω).const_add ν

private theorem interval_gap_pos {ν ω : ℝ} (hω : |ω| < ν) : 0 < ν^2-ω^2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hω
  nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < ν+ω by linarith)]

/-- Actual expected first-return time of Claude's three-state Q. -/
theorem exchange_interval_return (ν ω : ℝ) (hω : |ω| < ν) :
    (expectedFirstReturn (MollerChain.Q (ν-ω) (ν+ω)) MollerChain.State.empty - 1) /
      (4*ν^2) = (ν^2-ω^2)⁻¹ := by
  have hn : 0 < ν := lt_of_le_of_lt (abs_nonneg _) hω
  have hprod : 0 < (ν-ω)*(ν+ω) := by have := interval_gap_pos hω; nlinarith
  rw [MollerChain.expectedFirstReturn_empty _ _ hprod]
  unfold MollerChain.T
  rw [show ν-ω+(ν+ω) = 2*ν by ring, show (ν-ω)*(ν+ω) = ν^2-ω^2 by ring]
  have hd := (interval_gap_pos hω).ne'
  field_simp [hn.ne', hd]
  ring

/-- The actual canonical top form on the positive FourLegBridge slice in
the affine coordinate y₁ = ν+ω. Its canonical coefficient in dω is
`2*ν/(ν^2-ω^2)`. -/
theorem exchange_interval_form (ν ω : ℝ) (hω : |ω| < ν) :
    kinematicForm (intervalDatum ν) exchangeAnchors (intervalSlack ν ω) =
      (2*ν*(ν^2-ω^2)⁻¹) • sliceVolume exchangeAnchors := by
  obtain ⟨hminus,hplus⟩ := abs_lt.mp hω
  have hν : 0 < ν := lt_of_le_of_lt (abs_nonneg _) hω
  have hstu : 2*ν + -(ν-ω) + -(ν+ω) = 0 := by ring
  have h₁ : -(ν-ω) < 0 := by linarith
  have h₂ : -(ν+ω) < 0 := by linarith
  have ht := (physical_trace (2*ν) (-(ν-ω)) (-(ν+ω)) hstu h₁ h₂).2
  let c := intervalDatum ν
  let y := intervalSlack ν ω
  have hpos : ∀ I ∈ intervalTerms Finset.univ, 0 < c I := by intro I _; dsimp [c,intervalDatum]; positivity
  have hy : ∑ i, y i = scale c := (exchange_interval_chart ν ω hω).1
  have hi : InInterior c y := (exchange_interval_chart ν ω hω).2.1
  rw [← observationForm_eq_kinematicForm (by decide) c exchangeAnchors y hpos hy hi]
  unfold observationForm
  have ht' : planarReturn (by decide) c y hpos hy hi - 1 =
      (2*ν)^2 / ((-(ν-ω))*(-(ν+ω))) := by
    simpa only [c,y,intervalDatum,intervalSlack,neg_neg] using ht
  rw [ht', scale_eq]
  congr 1
  change (2*ν)^2 / ((-(ν-ω))*(-(ν+ω))) / (2*ν)^((2:ℕ)-1) = _
  rw [show (-(ν-ω))*(-(ν+ω)) = ν^2-ω^2 by ring]
  norm_num
  field_simp [hν.ne', (interval_gap_pos hω).ne']

/-- The four-state Maxwell expectation, calibrated to the unit impulse,
has precisely the affine interval coefficient divided by its length. -/
theorem exchange_interval_measured (δ ν ω : ℝ) (hδ : 0 < δ) (hω : |ω| < ν) :
    transferReading δ (maxwellRho δ ν) (2+δ^2*ω^2) =
      (expectedFirstReturn (MollerChain.Q (ν-ω) (ν+ω)) MollerChain.State.empty - 1) /
        (4*ν^2) := by
  rw [exchange_interval_return ν ω hω]
  exact measured_transfer δ ν ω hδ (lt_of_le_of_lt (abs_nonneg _) hω) (interval_gap_pos hω).ne'

/-- In the positive chamber the scalar is measured by a convergent
bilateral sum of actual four-state correlations, including nonzero energy. -/
theorem exchange_interval_bilateral (δ ν ω : ℝ) (hδ : 0 < δ) (hω : |ω| < ν) :
    let z := (maxwellRho δ |ω|)⁻¹
    let ρ := maxwellRho δ ν
    impulseScale δ ρ *
      ((∑' n : ℕ, measuredMoment δ ν n * z^n) +
       (∑' n : ℕ, measuredMoment δ ν n * (z⁻¹)^n) - 1) = (ν^2-ω^2)⁻¹ := by
  let r := maxwellRho δ |ω|
  let ρ := maxwellRho δ ν
  have hp : 0 < r := maxwellRho_pos _ _
  have hρ : 0 < ρ := maxwellRho_pos _ _
  have hr : ρ < r := by
    apply Real.exp_lt_exp.mpr
    have harg : δ*|ω|/2 < δ*ν/2 := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hω hδ) (by norm_num)
    have hh := Real.arsinh_strictMono harg
    linarith
  have hle : r ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hh : 0 ≤ Real.arsinh (δ*|ω|/2) := Real.arsinh_nonneg_iff.mpr (by positivity)
    linarith
  have hf : ‖ρ * r⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hρ (inv_pos.mpr hp)), ← div_eq_mul_inv, div_lt_one hp]
    exact hr
  have hb : ‖ρ * (r⁻¹)⁻¹‖ < 1 := by
    rw [inv_inv, Real.norm_eq_abs, abs_of_pos (mul_pos hρ hp)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hρ.le hle) (lt_of_lt_of_le hr hle)
  have hcal : r⁻¹ + (r⁻¹)⁻¹ = 2+δ^2*ω^2 := by
    rw [inv_inv, add_comm r⁻¹ r, maxwellRho_recurrence, sq_abs]
  have h := bilateral_reading δ ν r⁻¹ (inv_ne_zero hp.ne') hf hb
  dsimp only at h ⊢
  rw [h, hcal]
  exact measured_transfer δ ν ω hδ (lt_of_le_of_lt (abs_nonneg _) hω) (interval_gap_pos hω).ne'

/-- For a fixed tree assignment, each independent exchanged edge supplies
one such scalar factor. A line denominator coefficient can be multiplied
by the whole measured or return-time product with identical results. -/
theorem exchange_interval_product {E : Type*} (edges : Finset E)
    (δ : ℝ) (ν ω : E → ℝ) (hδ : 0 < δ) (hω : ∀ e ∈ edges, |ω e| < ν e) (lineFactor : ℝ) :
    lineFactor * (∏ e ∈ edges, transferReading δ (maxwellRho δ (ν e)) (2+δ^2*(ω e)^2)) =
      lineFactor * (∏ e ∈ edges,
        (expectedFirstReturn (MollerChain.Q (ν e-ω e) (ν e+ω e)) MollerChain.State.empty - 1) /
          (4*(ν e)^2)) := by
  congr 1
  exact Finset.prod_congr rfl (fun e he => exchange_interval_measured δ (ν e) (ω e) hδ (hω e he))

/-- Exactly the closed interval gives a stochastic Q. The endpoints are
degenerate chains and do not lie in the finite positive return formula. -/
theorem exchange_interval_stochastic_iff (ν ω : ℝ) (hν : 0 < ν) :
    ((∀ a b, 0 ≤ MollerChain.Q (ν-ω) (ν+ω) a b) ∧
      ∀ a, ∑ b, MollerChain.Q (ν-ω) (ν+ω) a b = 1) ↔ |ω| ≤ ν := by
  have hC : ν-ω+(ν+ω) ≠ 0 := by linarith
  constructor
  · intro h
    have hp := (MollerChain.nonneg_iff _ _ hC).mp h.1
    rw [abs_le]
    constructor
    · by_contra! hn
      exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    · by_contra! hn
      exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  · intro h
    obtain ⟨hl,hr⟩ := abs_le.mp h
    exact ⟨(MollerChain.nonneg_iff _ _ hC).mpr (mul_nonneg (by linarith) (by linarith)),
      MollerChain.rowSum _ _ hC⟩

/-- A timelike transfer has a strictly negative continued scalar and a
negative entry of the actual three-state interval kernel. -/
theorem exchange_interval_timelike (δ ν ω : ℝ) (hδ : 0 < δ) (hν : 0 < ν)
    (ht : ν < |ω|) :
    transferReading δ (maxwellRho δ ν) (2+δ^2*ω^2) < 0 ∧
      ∃ a b, MollerChain.Q (ν-ω) (ν+ω) a b < 0 := by
  have hh : ν^2-ω^2 < 0 := by
    by_cases hw : 0 ≤ ω
    · rw [abs_of_nonneg hw] at ht
      nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < ω+ν by linarith)]
    · rw [abs_of_neg (lt_of_not_ge hw)] at ht
      nlinarith [mul_pos (show 0 < -ω-ν by linarith) (show 0 < -ω+ν by linarith)]
  refine ⟨?_,?_⟩
  · rw [measured_transfer δ ν ω hδ hν hh.ne]
    exact inv_lt_zero.mpr hh
  · by_contra! hn
    have hs := (exchange_interval_stochastic_iff ν ω hν).mp
      ⟨hn, MollerChain.rowSum _ _ (by linarith)⟩
    linarith

end
end MarkovScattering.ParticleExchange
