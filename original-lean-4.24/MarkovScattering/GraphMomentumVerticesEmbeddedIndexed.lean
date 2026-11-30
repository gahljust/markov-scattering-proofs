import MarkovScattering.GraphMomentumVerticesEmbedded

namespace MarkovScattering.GraphMomentum

noncomputable section

open Filter Topology

variable {n : ℕ} {E D L : Type*} [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype L] {G : EdgeJobs.Network (n+1) E}

abbrev NetworkIndexedContinuousVertices (G : EdgeJobs.Network (n+1) E) (D L : Type*) :=
  ∀ v, (IncidentEnds G.source G.target v → L) →
    C(UnitAddTorus D × (IncidentEnds G.source G.target v → UnitAddTorus D),ℂ)

/-- Each edge registers its momentum and its two internal labels. The
detector tests only the final momentum balance and phase. -/
def sampledEmbeddedIndexedGraph (k : ℕ) (G : EdgeJobs.Network (n+1) E)
    (w : E → L × L → C(UnitAddTorus D,ℂ)) (g : NetworkIndexedContinuousVertices G D L)
    (shift : E → UnitAddTorus D) : ℂ :=
  indexedReadout G.source G.target
    (fun e q => w e q.2 (shift e + RoutingTree.gridMap k q.1))
    (fun v _ ends => g v (fun flag => (ends flag).2)
      (incidenceDivergence G.source G.target shift v, fun flag =>
        signedEnds G.source G.target shift v flag + RoutingTree.gridMap k (ends flag).1))
    (0 : Fin (n+1) → D → ZMod (k+1)) /
      ((k+1 : ℕ) : ℂ)^((Fintype.card E - n) * Fintype.card D)

theorem sampledEmbeddedIndexedGraph_eq_sum (k : ℕ)
    (w : E → L × L → C(UnitAddTorus D,ℂ)) (g : NetworkIndexedContinuousVertices G D L)
    (shift : E → UnitAddTorus D) :
    sampledEmbeddedIndexedGraph k G w g shift =
      ∑ r : E → L × L, sampledEmbeddedVertexGraph k G (fun e => w e (r e))
        (fun v => g v (fun h => endIndex r h.val)) shift := by
  classical
  unfold sampledEmbeddedIndexedGraph
  rw [indexedReadout_eq_sum_registeredReadout,Finset.sum_div]
  rfl

namespace EmbeddedTree

variable (T : EmbeddedTree G n)

/-- The independent compact-momentum integral, summed over all internal
indices. The integrands evaluate each matrix entry and local tensor. -/
def embeddedIndexedLoopIntegral (w : E → L × L → C(UnitAddTorus D,ℂ))
    (g : NetworkIndexedContinuousVertices G D L) (x : Fin (n+1) → UnitAddTorus D) : ℂ :=
  ∑ r : E → L × L, Grid.haar (T.embeddedVertexLoopIntegrand (fun e => w e (r e))
    (fun v => g v (fun h => endIndex r h.val)) x)

/-- The finite experiment in the original graph labels, with separate
edge and vertex steps, converges to the full compact loop contraction. -/
theorem sampledEmbeddedIndexedGraph_tendsto
    (w : E → L × L → C(UnitAddTorus D,ℂ)) (g : NetworkIndexedContinuousVertices G D L)
    (shift : E → UnitAddTorus D) :
    Tendsto (fun k => sampledEmbeddedIndexedGraph k G w g shift) atTop
      (𝓝 (T.embeddedIndexedLoopIntegral w g (incidenceDivergence G.source G.target shift))) := by
  classical
  simp_rw [sampledEmbeddedIndexedGraph_eq_sum,embeddedIndexedLoopIntegral]
  exact tendsto_finset_sum _ (fun r _ => T.sampledEmbeddedVertexGraph_tendsto
    (fun e => w e (r e)) (fun v => g v (fun h => endIndex r h.val)) shift)

/-- The contracted loop integral depends neither on spanning tree nor on
the selected particular flow of a given balanced external injection. -/
theorem embeddedIndexedLoopIntegral_tree_independent (U : EmbeddedTree G n)
    (w : E → L × L → C(UnitAddTorus D,ℂ)) (g : NetworkIndexedContinuousVertices G D L)
    (x : Fin (n+1) → UnitAddTorus D) (hx : ∑ v, x v = 0) :
    T.embeddedIndexedLoopIntegral w g x = U.embeddedIndexedLoopIntegral w g x := by
  unfold embeddedIndexedLoopIntegral
  exact Finset.sum_congr rfl (fun r _ => T.embeddedVertexLoopIntegral_tree_independent U
    (fun e => w e (r e)) (fun v => g v (fun h => endIndex r h.val)) x hx)

end EmbeddedTree

/-- Every connected nonempty graph admits the original-label compact
continuum construction at any balanced external injection. -/
theorem connected_sampledEmbeddedIndexedGraph_tendsto (hG : G.graph.Preconnected)
    (w : E → L × L → C(UnitAddTorus D,ℂ)) (g : NetworkIndexedContinuousVertices G D L)
    (x : Fin (n+1) → UnitAddTorus D) (hx : ∑ v, x v = 0) :
    ∃ shift : E → UnitAddTorus D, incidenceDivergence G.source G.target shift = x ∧
      ∀ T : EmbeddedTree G n, Tendsto (fun k => sampledEmbeddedIndexedGraph k G w g shift) atTop
        (𝓝 (T.embeddedIndexedLoopIntegral w g x)) := by
  obtain ⟨shift,hshift⟩ := (network_divergence_image (G := G) (by omega) hG x).2 hx
  exact ⟨shift,hshift,fun T => hshift ▸ T.sampledEmbeddedIndexedGraph_tendsto w g shift⟩

end
end MarkovScattering.GraphMomentum
