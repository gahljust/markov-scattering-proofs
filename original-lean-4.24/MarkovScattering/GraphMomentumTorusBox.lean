import MarkovScattering.GraphMomentumGrid

/-!
The product Haar measure used by the momentum grids is the pushforward
of normalized Lebesgue measure on any full-period box.
-/

namespace MarkovScattering.GraphMomentum.Grid

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

attribute [local instance] Real.fact_zero_lt_one

private theorem scale_interval (b l u : ℝ) (hb : 0 < b) :
    MeasurePreserving (b * ·) (ENNReal.ofReal b • (volume.restrict (Icc l u) : Measure ℝ))
      (volume.restrict (Icc (b*l) (b*u))) := by
  have hm : Measurable (b * ·) := measurable_const_mul b
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have he := congrArg (fun μ : Measure ℝ => μ (s ∩ Icc (b*l) (b*u)))
    (Real.smul_map_volume_mul_left hb.ne')
  dsimp only at he
  rw [Measure.smul_apply, smul_eq_mul, abs_of_pos hb,
    Measure.map_apply hm (hs.inter measurableSet_Icc), preimage_inter,
    preimage_const_mul_Icc _ _ hb, mul_div_cancel_left₀ _ hb.ne',
    mul_div_cancel_left₀ _ hb.ne'] at he
  exact he

private theorem one_circle_period (c : ℝ) :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Icc c (c+1))) AddCircle.haarAddCircle := by
  have h := UnitAddCircle.measurePreserving_mk c
  have he : (volume.restrict (Ioc c (c+1)) : Measure ℝ) = volume.restrict (Icc c (c+1)) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rwa [he, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h

private theorem scaled_circle_period (b l u : ℝ) (hb : 0 < b) (period : b*u = b*l+1) :
    MeasurePreserving (fun x : ℝ => ((b*x : ℝ) : UnitAddCircle))
      (ENNReal.ofReal b • (volume.restrict (Icc l u) : Measure ℝ))
      AddCircle.haarAddCircle := by
  have h := scale_interval b l u hb
  rw [period] at h
  exact (one_circle_period (b*l)).comp h

variable {d : Type*} [Fintype d]

/-- The real box of chord momenta with the same scalar endpoints in
every coordinate. -/
def momentumBox (d : Type*) (l u : ℝ) : Set (d → ℝ) :=
  Set.univ.pi (fun _ : d => Icc l u)

def productHaar (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private theorem scaled_pi_measure (b l u : ℝ) :
    Measure.pi (fun _ : d => ENNReal.ofReal b • (volume.restrict (Icc l u) : Measure ℝ)) =
      ENNReal.ofReal b ^ Fintype.card d • (volume.restrict (momentumBox d l u)) := by
  haveI : IsFiniteMeasure (volume.restrict (Icc l u) : Measure ℝ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  haveI : IsFiniteMeasure (ENNReal.ofReal b • (volume.restrict (Icc l u) : Measure ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [momentumBox, volume_pi, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-- Scaling a full-period box onto the torus preserves the normalized
product Haar measure. This equality of measures precedes integration. -/
theorem measurePreserving_period_box {b l u : ℝ} (hb : 0 < b) (period : b*u = b*l+1) :
    MeasurePreserving (fun x : d → ℝ => fun i : d => ((b*x i : ℝ) : UnitAddCircle))
      (ENNReal.ofReal b ^ Fintype.card d • volume.restrict (momentumBox d l u))
      (productHaar d) := by
  rw [← scaled_pi_measure, productHaar]
  exact measurePreserving_pi _ _ (fun _ : d => scaled_circle_period b l u hb period)

section Integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Bochner integral for any continuous torus function, on a box
that maps to a full unit period in each coordinate. -/
theorem integral_haar_eq_period_box {b l u : ℝ} (hb : 0 < b) (period : b*u = b*l+1)
    (f : UnitAddTorus d → F) (hf : Continuous f) :
    (∫ x, f x ∂productHaar d) =
      b ^ Fintype.card d •
        ∫ x in momentumBox d l u, f (fun i => ((b*x i : ℝ) : UnitAddCircle)) := by
  have hp := measurePreserving_period_box (d := d) hb period
  have hf' : AEStronglyMeasurable f (productHaar d) := hf.aestronglyMeasurable
  rw [← hp.map_eq] at hf'
  have he := integral_map hp.measurable.aemeasurable hf'
  rw [hp.map_eq, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb.le] at he
  exact he

/-- No Jacobian factor is needed on a literal unit-period box. -/
theorem integral_haar_eq_unit_box (c : ℝ) (f : UnitAddTorus d → F) (hf : Continuous f) :
    (∫ x, f x ∂productHaar d) =
      ∫ x in momentumBox d c (c+1), f (fun i => (x i : UnitAddCircle)) := by
  simpa only [one_mul, one_pow, one_smul] using
    integral_haar_eq_period_box (d := d) (b := 1) (l := c) (u := c+1)
      zero_lt_one (by simp) f hf

/-- Rescaling a physical momentum by a/(2π) supplies one Jacobian
factor per chord. The endpoints cover an entire torus period. -/
theorem integral_haar_eq_rescaled_box (a : ℝ) (ha : 0 < a)
    (f : UnitAddTorus d → F) (hf : Continuous f) :
    (∫ x, f x ∂productHaar d) =
      (a / (2 * Real.pi)) ^ Fintype.card d •
        ∫ k in momentumBox d (-Real.pi/a) (Real.pi/a),
          f (fun i => ((a / (2 * Real.pi) * k i : ℝ) : UnitAddCircle)) := by
  have hb : 0 < a / (2 * Real.pi) := by positivity
  have period : a / (2*Real.pi) * (Real.pi/a) =
      a / (2*Real.pi) * (-Real.pi/a) + 1 := by
    field_simp [ha.ne', Real.pi_ne_zero]
    ring
  exact integral_haar_eq_period_box hb period f hf

end Integral

/-- The exact complex-valued identity for the Haar limit of the momentum
grid samples, with the physical Lebesgue box and Jacobian made explicit. -/
theorem haar_eq_rescaled_box (a : ℝ) (ha : 0 < a) (f : C(UnitAddTorus d, ℂ)) :
    haar f =
      (↑((a / (2 * Real.pi)) ^ Fintype.card d) : ℂ) *
        ∫ k in Set.univ.pi (fun _ : d => Set.Icc (-Real.pi/a) (Real.pi/a)),
          f (fun i => ((a / (2 * Real.pi) * k i : ℝ) : UnitAddCircle)) := by
  change (∫ x, f x ∂productHaar d) = _
  simpa only [momentumBox, Complex.real_smul] using
    integral_haar_eq_rescaled_box a ha (fun x => f x) f.continuous

omit [Fintype d] in
theorem momentumBox_eq_Icc (l u : ℝ) :
    momentumBox d l u = Set.Icc (fun _ : d => l) (fun _ : d => u) := by
  ext x
  simp [momentumBox, Pi.le_def]

/-- Real-valued version with the Jacobian written as multiplication. -/
theorem integral_haar_eq_rescaled_box_real (a : ℝ) (ha : 0 < a)
    (f : UnitAddTorus d → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂productHaar d) =
      (a / (2 * Real.pi)) ^ Fintype.card d *
        ∫ k in Set.univ.pi (fun _ : d => Set.Icc (-Real.pi/a) (Real.pi/a)),
          f (fun i => ((a / (2 * Real.pi) * k i : ℝ) : UnitAddCircle)) := by
  simpa only [momentumBox, smul_eq_mul] using integral_haar_eq_rescaled_box a ha f hf

open Filter Topology in
/-- The normalized Lebesgue box integral is also the actual limit of
finite momentum-grid observations. -/
theorem average_tendsto_rescaled_box [DecidableEq d]
    (a : ℝ) (ha : 0 < a) (f : C(UnitAddTorus d, ℂ)) :
    Tendsto (fun k => average k f) atTop
      (𝓝 ((↑((a/(2*Real.pi)) ^ Fintype.card d) : ℂ) *
        ∫ k in Set.univ.pi (fun _ : d => Set.Icc (-Real.pi/a) (Real.pi/a)),
          f (fun i => ((a / (2 * Real.pi) * k i : ℝ) : UnitAddCircle)))) := by
  rw [← haar_eq_rescaled_box a ha f]
  exact average_tendsto f

end

end MarkovScattering.GraphMomentum.Grid
