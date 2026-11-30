import MarkovScattering.GraphMomentumVertices
import MarkovScattering.GraphMomentumSpanningFiber

open scoped BigOperators

namespace MarkovScattering.GraphMomentum

noncomputable section

variable {E K : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] [AddCommGroup K]
  {n : ℕ} {G : EdgeJobs.Network (n+1) E}

/-- On a connected graph, eliminate the constraints by routing momentum
through any embedded spanning tree. All supplied vertex tensors remain
evaluations on the resulting incident momenta, including both ends of loops. -/
theorem EmbeddedTree.registeredReadout_eq_chord_vertex_sum (T : EmbeddedTree G n)
    (w : E → K → ℂ) (g : VertexFactors G.source G.target K)
    (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) :
    registeredReadout G.source G.target w g x =
      ∑ r : T.Chord → K, (∏ e, w e (T.restoreFlow x r e)) *
        ∏ v, g v (x v) (signedEnds G.source G.target (T.restoreFlow x r) v) := by
  classical
  rw [registeredReadout_eq_constrainedVertexSum,constrainedVertexSum]
  let F (q : E → K) : ℂ := (∏ e, w e (q e)) * ∏ v, g v (x v) (signedEnds G.source G.target q v)
  change (∑ q : E → K, if incidenceDivergence G.source G.target q = x then F q else 0) = _
  rw [← Finset.sum_filter]
  have hSubtype : (∑ q ∈ Finset.univ.filter
      (fun q : E → K => incidenceDivergence G.source G.target q = x), F q) =
        ∑ q : {q : E → K // incidenceDivergence G.source G.target q = x}, F q.val :=
    Finset.sum_subtype _ (fun q => by simp) F
  rw [hSubtype]
  exact ((T.fiberEquiv x hx).symm.sum_comp
    (fun q : {q : E → K // incidenceDivergence G.source G.target q = x} => F q.val)).symm

end

end MarkovScattering.GraphMomentum
