import MarkovScattering.GraphMomentumFlatLimit
import MarkovScattering.GraphMomentumSpanningFiber

/-! The unbounded one-component massive scalar limit on original edge labels.
An embedded spanning tree supplies the integration coordinates and the finite
experiments use the generated routing presentation. -/

namespace MarkovScattering.GraphMomentum
noncomputable section

open MeasureTheory Filter Topology

namespace EmbeddedTree

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
  {G : EdgeJobs.Network (n+1) E} (T : EmbeddedTree G n)

private theorem restored_tree_square (x : Fin (n+1) → ℝ) (r : T.Chord → ℝ) (i : Fin n) :
    (T.restoreFlow x r (T.edge i)) ^ 2 =
      (T.tree.route (T.pullBalance x -
        RoutingTree.chordBalance T.chordSource T.chordTarget r) i) ^ 2 := by
  have h := congrArg (fun p : (Fin n → ℝ) × (T.Chord → ℝ) => p.1 i)
    (T.flowCoordinates.apply_symm_apply
      (T.tree.route (T.pullBalance x -
        RoutingTree.chordBalance T.chordSource T.chordTarget r), r))
  change T.align i (T.restoreFlow x r (T.edge i)) =
    T.tree.route (T.pullBalance x - RoutingTree.chordBalance T.chordSource T.chordTarget r) i at h
  rw [← h]
  unfold align
  split <;> ring

private theorem restored_chord_value (x : Fin (n+1) → ℝ) (r : T.Chord → ℝ) (c : T.Chord) :
    T.restoreFlow x r c.val = r c := by
  exact congrArg (fun p : (Fin n → ℝ) × (T.Chord → ℝ) => p.2 c)
    (T.flowCoordinates.apply_symm_apply
      (T.tree.route (T.pullBalance x -
        RoutingTree.chordBalance T.chordSource T.chordTarget r), r))

/-- Ordinary massive scalar edge weights in the original graph orientations,
evaluated on the unique restored flow at a fixed set of chord energies. -/
def flatNetworkIntegrand (m : E → ℝ) (x : Fin (n+1) → ℝ) (r : T.Chord → ℝ) : ℝ :=
  ∏ e : E, ((m e)^2 + (T.restoreFlow x r e)^2)⁻¹

private theorem flatNetworkIntegrand_eq (m : E → ℝ) (x : Fin (n+1) → ℝ) (r : T.Chord → ℝ) :
    T.flatNetworkIntegrand m x r =
      (∏ i : Fin n, ((m (T.edge i))^2 +
        (FlatLoops.routed T.tree T.chordSource T.chordTarget (T.pullBalance x) i r)^2)⁻¹) *
      ∏ c : T.Chord, ((m c.val)^2 + (r c)^2)⁻¹ := by
  unfold flatNetworkIntegrand
  rw [← T.edgeEquiv.prod_comp,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [T.edgeEquiv_inl,T.restored_tree_square]
    rfl
  · apply Finset.prod_congr rfl
    intro c _
    rw [T.edgeEquiv_inr,T.restored_chord_value]

/-- Lebesgue integration in the original network's independent chord
energies with one Fourier normalization factor per chord. -/
def flatNetworkIntegral (m : E → ℝ) (x : Fin (n+1) → ℝ) : ℝ :=
  (1/(2*Real.pi)) ^ Fintype.card T.Chord *
    ∫ r : T.Chord → ℝ, T.flatNetworkIntegrand m x r

private def pulledInjection (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) :
    {z : Fin (n+1) → ℝ // ∑ i, z i = 0} :=
  ⟨T.pullBalance x.1,T.pullBalance_balanced x.1 x.2⟩

/-- The finite experiments associated to the routing presentation, with
masses and injections inherited from the original labelled graph. -/
def flatNetworkCalibrated (k : ℕ) {a : ℝ} (ha : 0 < a)
    {m : E → ℝ} (hm : ∀ e, 0 < m e)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) : ℂ :=
  FlatLoops.calibrated k ha T.tree T.chordSource T.chordTarget
    (fun i => hm (T.edge i)) (fun c : T.Chord => hm c.val) (T.pulledInjection x)

theorem flatNetworkIntegrand_integrable {m : E → ℝ} (hm : ∀ e, 0 < m e)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) :
    Integrable (T.flatNetworkIntegrand m x.1) := by
  change Integrable (fun r => T.flatNetworkIntegrand m x.1 r)
  simp_rw [flatNetworkIntegrand_eq]
  exact FlatLoops.physical_integrable T.tree T.chordSource T.chordTarget
    (fun i => hm (T.edge i)) (fun c : T.Chord => hm c.val) (T.pulledInjection x)

theorem finite_markov_to_flatNetwork {m : E → ℝ} (hm : ∀ e, 0 < m e)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ k in atTop,
      dist (T.flatNetworkCalibrated k ha hm x) (T.flatNetworkIntegral m x.1 : ℂ) < ε := by
  have hI : T.flatNetworkIntegral m x.1 = FlatLoops.physicalIntegral
      T.tree T.chordSource T.chordTarget (fun i => m (T.edge i)) (fun c : T.Chord => m c.val)
      (T.pulledInjection x) := by
    simp_rw [flatNetworkIntegral,flatNetworkIntegrand_eq,FlatLoops.physicalIntegral,pulledInjection]
  rw [hI]
  exact FlatLoops.finite_markov_to_flat T.tree T.chordSource T.chordTarget
    (fun i => hm (T.edge i)) (fun c : T.Chord => hm c.val) (T.pulledInjection x) hε

end EmbeddedTree

/-- A connected network with positive edge masses admits a finite stochastic
approximation and an absolutely integrable real-energy contraction. -/
theorem connected_finite_markov_to_flatNetwork {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (G : EdgeJobs.Network (n+1) E) (hG : G.graph.Preconnected)
    {m : E → ℝ} (hm : ∀ e, 0 < m e)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) :
    ∃ T : EmbeddedTree G n, Integrable (T.flatNetworkIntegrand m x.1) ∧
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ k in atTop,
          dist (T.flatNetworkCalibrated k ha hm x) (T.flatNetworkIntegral m x.1 : ℂ) < ε := by
  let T := spanningTree G hG
  exact ⟨T,T.flatNetworkIntegrand_integrable hm x,fun _ hε => T.finite_markov_to_flatNetwork hm x hε⟩

end
end MarkovScattering.GraphMomentum
