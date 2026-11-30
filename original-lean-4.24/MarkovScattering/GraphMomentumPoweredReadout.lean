import MarkovScattering.GraphMomentumPowered
import MarkovScattering.GraphMomentumFlatLimit

/-! A finite Markov realization of an unbounded, ultraviolet-convergent
Euclidean scalar graph integral in any fixed dimension. Each chord has a
specified propagator power p with 2p>d. -/

namespace MarkovScattering.GraphMomentum.Powered
noncomputable section
open MeasureTheory Filter Topology RoutingTree Lattice
variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] {n : ℕ}

omit [DecidableEq C] [DecidableEq D] in
theorem uncurry_preserves_volume :
    MeasurePreserving (MeasurableEquiv.curry C D ℝ).symm volume volume := by
  refine ⟨(MeasurableEquiv.curry C D ℝ).symm.measurable,?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (MeasurableEquiv.curry C D ℝ).symm.measurable (MeasurableSet.univ_pi hs)]
  have hp : (MeasurableEquiv.curry C D ℝ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun c => Set.univ.pi (fun j => s (c,j))) := by
    ext r
    simp only [Set.mem_preimage,Set.mem_univ_pi,Prod.forall]
    rfl
  rw [hp]
  change (Measure.pi fun _ : C => (volume : Measure (D → ℝ))) _ = _
  rw [Measure.pi_pi]
  simp only [volume_pi,Measure.pi_pi,Fintype.prod_prod_type]

def angles (a : ℝ) : (D → ℝ) →+ UnitAddTorus D where
  toFun k i := FlatLoops.phaseMap a (k i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def circleLine {m a : ℝ} (hm : 0 < m) (ha : 0 < a) : C(UnitAddTorus D,ℂ) :=
  (↑(a^2) : ℂ) • propagator ((a*m)^2) (sq_pos_of_pos (mul_pos ha hm))

omit [DecidableEq D] in
theorem circleLine_phase {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (k : D → ℝ) :
    circleLine hm ha (angles a k) = (flatLine m a k : ℂ) := by
  have h : angles a k = angle a k := by
    funext i
    change ((a/(2*Real.pi)*k i : ℝ) : UnitAddCircle) = ((a*k i/(2*Real.pi) : ℝ) : UnitAddCircle)
    congr 1
    ring
  rw [h]
  exact rescaled_propagator hm ha k

abbrev Balance (n : ℕ) (K : Type*) [AddCommGroup K] := {x : Fin (n+1) → K // ∑ v, x v = 0}

def injection (a : ℝ) (x : Balance n (D → ℝ)) : Balance n (UnitAddTorus D) :=
  ⟨fun v => angles a (x.1 v),by rw [← map_sum,x.2,map_zero]⟩

def routing (T : RoutingTree n) (s t : C → Fin (n+1)) (x : Balance n (D → ℝ)) (i : Fin n) (r : C → D → ℝ) :=
  T.route (x.1-chordBalance s t r) i

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
private theorem routing_continuous (T : RoutingTree n) (s t : C → Fin (n+1)) (x : Balance n (D → ℝ)) (i : Fin n) :
    Continuous (routing T s t x i) :=
  (T.route_continuous i).comp (continuous_const.sub (chord_continuous s t))

def periodicWeight {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (p : C → ℕ) (x : Balance n (D → ℝ)) :=
  T.loopIntegrand s t (fun i => circleLine (ht i) ha) (fun j => (circleLine (hc j) ha)^(p j)) (injection a x)

omit [DecidableEq C] [DecidableEq D] in
theorem periodicWeight_phase {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (p : C → ℕ) (x : Balance n (D → ℝ)) (r : C → D → ℝ) :
    periodicWeight ha T s t ht hc p x (fun ij => FlatLoops.phaseMap a (r ij.1 ij.2)) =
      (graphWeight mt mc p (routing T s t x) a r : ℂ) := by
  have he : (fun v => angles a (x.1 v))-chordBalance s t (fun j => angles a (r j)) =
      fun v => angles a ((x.1-chordBalance s t r) v) := by
    rw [chordBalance_map]
    ext v j
    simp
  change (∏ i, circleLine (ht i) ha (T.route ((fun v => angles a (x.1 v))-chordBalance s t (fun j => angles a (r j))) i)) *
    (∏ j, (circleLine (hc j) ha (angles a (r j)))^(p j)) = _
  simp only [he,route_map,circleLine_phase,graphWeight,routing,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow]

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
private theorem box_preimage {a : ℝ} (ha : 0 < a) :
    (MeasurableEquiv.curry C D ℝ).symm ⁻¹'
      (Set.univ.pi (fun _ : C×D => Set.Icc (-Real.pi/a) (Real.pi/a))) = box a := by
  ext r
  simp only [box,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_univ_pi,Prod.forall,Set.mem_Icc]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro d
  change (-Real.pi/a ≤ r j d ∧ r j d ≤ Real.pi/a) ↔ |a*r j d| ≤ Real.pi
  rw [abs_le,div_le_iff₀ ha,le_div_iff₀ ha,mul_comm a]

omit [DecidableEq C] [DecidableEq D] in
theorem periodicWeight_integral {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (p : C → ℕ) (x : Balance n (D → ℝ)) :
    Grid.haar (periodicWeight ha T s t ht hc p x) =
      (↑((a/(2*Real.pi))^Fintype.card (C×D)) : ℂ) *
      (↑(∫ r in box a, graphWeight mt mc p (routing T s t x) a r) : ℂ) := by
  rw [Grid.haar_eq_rescaled_box a ha]
  congr 1
  let S := Set.univ.pi (fun _ : C×D => Set.Icc (-Real.pi/a) (Real.pi/a))
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← integral_indicator hS, ← (uncurry_preserves_volume (C := C) (D := D)).integral_comp']
  rw [← integral_complex_ofReal,← integral_indicator (measurable_box a)]
  apply integral_congr_ae
  filter_upwards with r
  have hmem : (MeasurableEquiv.curry C D ℝ).symm r ∈ S ↔ r ∈ box a := by
    change r ∈ (MeasurableEquiv.curry C D ℝ).symm ⁻¹' S ↔ _
    rw [show (MeasurableEquiv.curry C D ℝ).symm ⁻¹' S = box a from box_preimage ha]
  by_cases hr : r ∈ box a
  · rw [Set.indicator_of_mem (hmem.mpr hr),Set.indicator_of_mem hr]
    exact periodicWeight_phase ha T s t ht hc p x r
  · rw [Set.indicator_of_notMem (hmem.not.mpr hr),Set.indicator_of_notMem hr]

def finiteExperiment (k : ℕ) {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (p : C → ℕ) (x : Balance n (D → ℝ)) : ℂ :=
  (↑(a⁻¹^Fintype.card (C×D)) : ℂ) * RoutingTree.sampledGraph k T s t
    (fun i => circleLine (ht i) ha) (fun j => (circleLine (hc j) ha)^p j) (injection a x)

private def boxValue (a : ℝ) (T : RoutingTree n) (s t : C → Fin (n+1)) (mt : Fin n → ℝ) (mc : C → ℝ)
    (p : C → ℕ) (x : Balance n (D → ℝ)) : ℝ :=
  (1/(2*Real.pi)) ^ Fintype.card (C×D) * ∫ r in box a, graphWeight mt mc p (routing T s t x) a r

def continuumIntegral (T : RoutingTree n) (s t : C → Fin (n+1)) (mt : Fin n → ℝ) (mc : C → ℝ)
    (p : C → ℕ) (x : Balance n (D → ℝ)) : ℝ :=
  (1/(2*Real.pi)) ^ Fintype.card (C×D) * ∫ r, graphWeight mt mc p (routing T s t x) 0 r

private theorem at_spacing {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (p : C → ℕ) (x : Balance n (D → ℝ)) :
    Tendsto (fun k => finiteExperiment k ha T s t ht hc p x) atTop (𝓝 (boxValue a T s t mt mc p x : ℂ)) := by
  have h := (T.sampledGraph_tendsto s t (fun i => circleLine (ht i) ha)
    (fun j => (circleLine (hc j) ha)^p j) (injection a x)).const_mul (↑(a⁻¹^Fintype.card (C×D)) : ℂ)
  change Tendsto _ _ (𝓝 (_ * Grid.haar (periodicWeight ha T s t ht hc p x))) at h
  rw [periodicWeight_integral,← mul_assoc,← Complex.ofReal_mul,← mul_pow] at h
  have hfac : a⁻¹*(a/(2*Real.pi)) = 1/(2*Real.pi) := by field_simp [ha.ne']
  rw [hfac,← Complex.ofReal_mul] at h
  exact h

/-- The ultraviolet bound applies separately to each chord. For example in
four dimensions, three powers on every chord suffice for all loop orders. -/
theorem finite_markov_to_flat (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (p : C → ℕ) (hp : ∀ j, Fintype.card D < 2*p j) (x : Balance n (D → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ k in atTop,
      dist (finiteExperiment k ha T s t ht hc p x) (continuumIntegral T s t mt mc p x : ℂ) < ε := by
  have half : 0 < ε/2 := by linarith
  have hcont := (remove_spacing mt mc p (routing T s t x) ht hc (routing_continuous T s t x) hp).const_mul
    ((1/(2*Real.pi))^Fintype.card (C×D))
  have houter := Complex.continuous_ofReal.continuousAt.tendsto.comp hcont
  filter_upwards [(Metric.tendsto_nhds.mp houter _ half).filter_mono nhdsWithin_le_nhds] with a ha₀
  change dist (boxValue a T s t mt mc p x : ℂ) (continuumIntegral T s t mt mc p x : ℂ) < ε/2 at ha₀
  intro ha
  filter_upwards [Metric.tendsto_nhds.mp (at_spacing ha T s t ht hc p x) _ half] with k hk
  exact (dist_triangle _ (boxValue a T s t mt mc p x : ℂ) _).trans_lt (by linarith)

end
end MarkovScattering.GraphMomentum.Powered
