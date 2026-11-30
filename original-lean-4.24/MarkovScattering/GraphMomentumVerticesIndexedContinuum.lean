import MarkovScattering.GraphMomentumVerticesContinuum

namespace MarkovScattering.GraphMomentum.RoutingTree
noncomputable section

open Filter Topology

variable {n : ℕ} {C D L : Type*} [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype L]

abbrev ContinuousEdgeMatrices (n : ℕ) (C D L : Type*) :=
  Fin n ⊕ C → L × L → C(UnitAddTorus D,ℂ)

abbrev ContinuousIndexedVertexFactors (T : RoutingTree n) (s t : C → Fin (n+1)) (D L : Type*) :=
  ∀ v, (IncidentEnds (T.fullSource s) (T.fullTarget t) v → L) →
    C(UnitAddTorus D × (IncidentEnds (T.fullSource s) (T.fullTarget t) v → UnitAddTorus D),ℂ)

/-- Freeze one finite assignment of independent end labels, preserving the
full continuous dependence of each local vertex on its momenta. -/
def freezeContinuousIndices (T : RoutingTree n) (s t : C → Fin (n+1))
    (g : ContinuousIndexedVertexFactors T s t D L) (r : Fin n ⊕ C → L × L) :
    ContinuousVertexFactors T s t D :=
  fun v => g v (fun h => endIndex r h.val)

/-- A finite Markov observation. Each edge draws independent momentum and
two end labels. Vertex gates evaluate the tensor at their local ends. -/
def sampledIndexedVertexGraph (k : ℕ) (T : RoutingTree n) (s t : C → Fin (n+1))
    (w : ContinuousEdgeMatrices n C D L) (g : ContinuousIndexedVertexFactors T s t D L)
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) : ℂ :=
  indexedReadout (T.fullSource s) (T.fullTarget t)
    (fun e q => w e q.2 (T.shiftFlow x.1 e + gridMap k q.1))
    (fun v _ ends => g v (fun flag => (ends flag).2) (x.1 v, fun flag =>
      signedEnds (T.fullSource s) (T.fullTarget t) (T.shiftFlow x.1) v flag +
        gridMap k (ends flag).1))
    (0 : Fin (n+1) → D → ZMod (k+1)) / (Fintype.card (C × D → ZMod (k+1)) : ℂ)

theorem sampledIndexedVertexGraph_eq_sum (k : ℕ) (T : RoutingTree n) (s t : C → Fin (n+1))
    (w : ContinuousEdgeMatrices n C D L) (g : ContinuousIndexedVertexFactors T s t D L)
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) :
    sampledIndexedVertexGraph k T s t w g x =
      ∑ r : Fin n ⊕ C → L × L,
        sampledVertexGraph k T s t (fun e => w e (r e)) (T.freezeContinuousIndices s t g r) x := by
  classical
  unfold sampledIndexedVertexGraph
  rw [indexedReadout_eq_sum_registeredReadout,Finset.sum_div]
  rfl

/-- The continuum contraction is a finite sum of Haar integrals, one for
each choice of the two end indices on every edge. In each integral the
momentum variables are exactly the independent chord momenta. -/
def indexedVertexLoopIntegral (T : RoutingTree n) (s t : C → Fin (n+1))
    (w : ContinuousEdgeMatrices n C D L) (g : ContinuousIndexedVertexFactors T s t D L)
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) : ℂ :=
  ∑ r : Fin n ⊕ C → L × L,
    Grid.haar (T.vertexLoopIntegrand s t (fun e => w e (r e)) (T.freezeContinuousIndices s t g r) x)

/-- Internal matrix contraction and the compact momentum limit hold for
the same normalized stochastic experiments. -/
theorem sampledIndexedVertexGraph_tendsto (T : RoutingTree n) (s t : C → Fin (n+1))
    (w : ContinuousEdgeMatrices n C D L) (g : ContinuousIndexedVertexFactors T s t D L)
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) :
    Tendsto (fun k => sampledIndexedVertexGraph k T s t w g x) atTop
      (𝓝 (T.indexedVertexLoopIntegral s t w g x)) := by
  classical
  simp_rw [sampledIndexedVertexGraph_eq_sum,indexedVertexLoopIntegral]
  exact tendsto_finset_sum _ (fun r _ =>
    T.sampledVertexGraph_tendsto s t (fun e => w e (r e)) (T.freezeContinuousIndices s t g r) x)

end
end MarkovScattering.GraphMomentum.RoutingTree
