import MarkovScattering.GraphMomentumFlatReadout
import MarkovScattering.GraphMomentumTorusBox

/-! The full real Euclidean loop-energy integral of a massive scalar graph
is a limit of finite stochastic measurements. There is one independent real
frequency per chord. The momentum grid is refined before the lattice spacing
is removed. The result includes the Fourier measure dk/(2π) on each chord. -/

namespace MarkovScattering.GraphMomentum.FlatLoops
noncomputable section
open MeasureTheory Filter Topology RoutingTree
variable {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
private theorem box_eq {a : ℝ} (ha : 0 < a) : box (C := C) a =
    Set.univ.pi (fun _ : C => Set.Icc (-Real.pi/a) (Real.pi/a)) := by
  ext r
  simp only [box,Set.mem_setOf_eq,Set.mem_univ_pi,Set.mem_Icc]
  apply forall_congr'
  intro j
  rw [abs_le,div_le_iff₀ ha,le_div_iff₀ ha,mul_comm a]

/-- The desired unbounded graph integral, written directly with the ordinary
massive scalar propagators and conserved internal and external energy. -/
def physicalIntegral (T : RoutingTree n) (s t : C → Fin (n+1))
    (mt : Fin n → ℝ) (mc : C → ℝ) (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) : ℝ :=
  (1/(2*Real.pi)) ^ Fintype.card C *
    ∫ r : C → ℝ, (∏ i, ((mt i)^2 + (routed T s t x.1 i r)^2)⁻¹) * ∏ j, ((mc j)^2 + (r j)^2)⁻¹

def calibrated (k : ℕ) {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) : ℂ :=
  ((a⁻¹ ^ Fintype.card C : ℝ) : ℂ) * finiteGraph k ha T s t ht hc x

private def boxValue (a : ℝ) (T : RoutingTree n) (s t : C → Fin (n+1)) (mt : Fin n → ℝ) (mc : C → ℝ)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) : ℝ :=
  (1/(2*Real.pi)) ^ Fintype.card C * ∫ r in box a, weights mt mc (routed T s t x.1) a r

theorem grid_to_box {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) :
    Tendsto (fun k => calibrated k ha T s t ht hc x) atTop (𝓝 ((boxValue a T s t mt mc x : ℝ) : ℂ)) := by
  have h := (finiteGraph_tendsto ha T s t ht hc x).const_mul ((a⁻¹ ^ Fintype.card C : ℝ) : ℂ)
  rw [Grid.haar_eq_rescaled_box a ha,← box_eq ha] at h
  change Tendsto _ _ (𝓝 (_ * (_ * ∫ r in box a, torusWeight ha T s t ht hc x (fun i => phaseMap a (r i))))) at h
  simp_rw [torusWeight_phase] at h
  rw [integral_complex_ofReal,← mul_assoc,← Complex.ofReal_mul,← mul_pow] at h
  have hfac : a⁻¹*(a/(2*Real.pi)) = 1/(2*Real.pi) := by field_simp [ha.ne']
  rw [hfac,← Complex.ofReal_mul] at h
  exact h

omit [DecidableEq C] in
theorem physical_integrable (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) :
    Integrable (fun r : C → ℝ => (∏ i, ((mt i)^2 + (routed T s t x.1 i r)^2)⁻¹) *
      ∏ j, ((mc j)^2 + (r j)^2)⁻¹) := by
  have h := weights_integrable mt mc (routed T s t x.1) ht hc (routed_continuous T s t x.1) 0
  have hz : box (C := C) 0 = Set.univ := by ext r; simp [box,Real.pi_pos.le]
  rw [hz,Set.indicator_univ] at h
  apply h.congr
  filter_upwards with r
  simp [weights]

omit [DecidableEq C] in
private theorem box_to_physical (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) :
    Tendsto (fun a => boxValue a T s t mt mc x) (𝓝 (0:ℝ)) (𝓝 (physicalIntegral T s t mt mc x)) := by
  have h := (remove_spacing mt mc (routed T s t x.1) ht hc (routed_continuous T s t x.1)).const_mul
    ((1/(2*Real.pi))^Fintype.card C)
  simpa only [boxValue,physicalIntegral,weights,line_zero] using h

/-- For any tolerance, every sufficiently small positive spacing works and
then every sufficiently fine finite momentum grid works at that spacing. -/
theorem finite_markov_to_flat (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ k in atTop,
      dist (calibrated k ha T s t ht hc x) (physicalIntegral T s t mt mc x : ℂ) < ε := by
  have half : 0 < ε/2 := by linarith
  have houter := Complex.continuous_ofReal.continuousAt.tendsto.comp (box_to_physical T s t ht hc x)
  filter_upwards [(Metric.tendsto_nhds.mp houter _ half).filter_mono nhdsWithin_le_nhds] with a ha₀
  change dist (boxValue a T s t mt mc x : ℂ) (physicalIntegral T s t mt mc x : ℂ) < ε/2 at ha₀
  intro ha
  filter_upwards [Metric.tendsto_nhds.mp (grid_to_box ha T s t ht hc x) _ half] with k hk
  exact (dist_triangle _ (boxValue a T s t mt mc x : ℂ) _).trans_lt (by linarith)

end
end MarkovScattering.GraphMomentum.FlatLoops
