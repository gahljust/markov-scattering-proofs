import MarkovScattering.GraphMomentumPolygon4
import MarkovScattering.GraphMomentumTorusBox

/-! Calibrated finite momentum sampling for the absolutely convergent
one-loop lattice polygon. Each line is the Markov walk's measured propagator. -/

namespace MarkovScattering.GraphMomentum.Polygon
noncomputable section
open MeasureTheory Filter Topology Lattice
variable {D I : Type*} [Fintype D] [Fintype I]

/-- Rescaled massive propagator from the killed nearest-neighbour walk. -/
def measuredLine {m a : ℝ} (hm : 0 < m) (ha : 0 < a) : C(UnitAddTorus D, ℂ) :=
  (((a^2 : ℝ) : ℂ)) • propagator ((a*m)^2) (sq_pos_of_pos (mul_pos ha hm))

theorem measuredLine_from_signal {m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (p : UnitAddTorus D) (q : D × Bool) :
    measuredLine hm ha p = ((a^2 : ℝ) : ℂ) *
      ((∑' j, signal ((a*m)^2) p j (some q)) / (scale D ((a*m)^2) : ℂ)) := by
  rw [measured_propagator (sq_pos_of_pos (mul_pos ha hm))]
  rfl

/-- Shift each of the measured factors by its prescribed phase injection. -/
def torusWeights {a : ℝ} (ha : 0 < a) {m : I → ℝ} (hm : ∀ i, 0 < m i)
    (q : I → D → ℝ) : C(UnitAddTorus D, ℂ) where
  toFun k := ∏ i, measuredLine (hm i) ha (k + angle a (q i))
  continuous_toFun :=
    continuous_finset_prod _ fun i _ => (measuredLine (hm i) ha).continuous.comp
      (continuous_id.add continuous_const)

omit [Fintype D] in
private theorem angle_add (a : ℝ) (k q : D → ℝ) : angle a (k+q) = angle a k + angle a q := by
  funext j
  change ((a*(k j+q j)/(2*Real.pi) : ℝ) : UnitAddCircle) =
    ((a*k j/(2*Real.pi) : ℝ) : UnitAddCircle) + ((a*q j/(2*Real.pi) : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_add]
  congr 1
  ring

theorem torusWeights_angle {a : ℝ} (ha : 0 < a) {m : I → ℝ} (hm : ∀ i, 0 < m i)
    (q : I → D → ℝ) (k : D → ℝ) :
    torusWeights ha hm q (angle a k) = (weights m q a k : ℂ) := by
  change (∏ i, ((a^2 : ℝ) : ℂ) * propagator ((a*m i)^2) (sq_pos_of_pos (mul_pos ha (hm i)))
    (angle a k + angle a (q i))) = _
  rw [weights, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← angle_add, rescaled_propagator (hm i) ha]

/-- At finite grid size choose a momentum uniformly, apply each shifted walk
at that momentum, and use the physical Fourier normalization. -/
def calibrated [DecidableEq D] (n : ℕ) {a : ℝ} (ha : 0 < a) {m : I → ℝ}
    (hm : ∀ i, 0 < m i) (q : I → D → ℝ) : ℂ :=
  ((a⁻¹ ^ Fintype.card D : ℝ) : ℂ) * Grid.average n (torusWeights ha hm q)

private def fourierFactor (D : Type*) [Fintype D] : ℝ :=
  (1/(2*Real.pi))^Fintype.card D

omit [Fintype D] in
private theorem box_eq {a : ℝ} (ha : 0 < a) : FlatLoops.box (C := D) a =
    Set.univ.pi (fun _ : D => Set.Icc (-Real.pi/a) (Real.pi/a)) := by
  ext k
  simp only [FlatLoops.box, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]
  apply forall_congr'
  intro j
  rw [abs_le, div_le_iff₀ ha, le_div_iff₀ ha, mul_comm a]

/-- The fixed-spacing compact limit carries precisely (dk/(2π)) per coordinate. -/
theorem grid_to_box [DecidableEq D] {a : ℝ} (ha : 0 < a) {m : I → ℝ}
    (hm : ∀ i, 0 < m i) (q : I → D → ℝ) :
    Tendsto (fun n => calibrated n ha hm q) atTop
      (𝓝 (((fourierFactor D * ∫ k in FlatLoops.box a, weights m q a k : ℝ) : ℂ))) := by
  have h := (Grid.average_tendsto (torusWeights ha hm q)).const_mul
    ((a⁻¹ ^ Fintype.card D : ℝ) : ℂ)
  rw [Grid.haar_eq_rescaled_box a ha, ← box_eq ha] at h
  change Tendsto _ _ (𝓝 (_ * (_ * ∫ k in FlatLoops.box a,
    torusWeights ha hm q (fun j => ((a/(2*Real.pi)*k j : ℝ) : UnitAddCircle))))) at h
  have hangle (k : D → ℝ) :
      (fun j => ((a/(2*Real.pi)*k j : ℝ) : UnitAddCircle)) = angle a k := by
    funext j
    unfold angle
    congr 1
    ring
  simp_rw [hangle, torusWeights_angle] at h
  rw [integral_complex_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow] at h
  have hfac : a⁻¹*(a/(2*Real.pi)) = 1/(2*Real.pi) := by field_simp [ha.ne']
  rw [hfac, ← Complex.ofReal_mul] at h
  exact h

/-- The exact real continuum value with the Fourier normalization. -/
def physicalIntegral (m : I → ℝ) (q : I → D → ℝ) : ℝ :=
  fourierFactor D * ∫ k : D → ℝ, ∏ i, ((m i)^2+∑ j, (k j+q i j)^2)⁻¹

/-- For all sufficiently small positive spacings, all sufficiently fine
finite Markov momentum grids yield the continuum polygon within the tolerance. -/
theorem finite_markov_to_polygon [DecidableEq D] {m : I → ℝ} (hm : ∀ i, 0 < m i)
    (q : I → D → ℝ) (h : Fintype.card D < 2 * Fintype.card I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ n in atTop,
      dist (calibrated n ha hm q) (physicalIntegral m q : ℂ) < ε := by
  have half : 0 < ε/2 := by linarith
  have houter := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((remove_spacing m q hm h).const_mul (fourierFactor D))
  filter_upwards [(Metric.tendsto_nhds.mp houter _ half).filter_mono nhdsWithin_le_nhds] with a hbox
  change dist ((fourierFactor D * ∫ k in FlatLoops.box a, weights m q a k : ℝ) : ℂ)
    (physicalIntegral m q : ℂ) < ε/2 at hbox
  intro ha
  filter_upwards [Metric.tendsto_nhds.mp (grid_to_box ha hm q) _ half] with n hn
  exact (dist_triangle _ ((fourierFactor D * ∫ k in FlatLoops.box a, weights m q a k : ℝ) : ℂ) _).trans_lt
    (by linarith)

/-- In four momentum dimensions, three ordinary massive lines suffice. -/
theorem finite_markov_to_polygon4 {m : I → ℝ} (hm : ∀ i, 0 < m i) (q : I → Fin 4 → ℝ)
    (h : 3 ≤ Fintype.card I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ n in atTop,
      dist (calibrated n ha hm q) (physicalIntegral m q : ℂ) < ε :=
  finite_markov_to_polygon hm q (by rw [Fintype.card_fin]; omega) hε

end
end MarkovScattering.GraphMomentum.Polygon
