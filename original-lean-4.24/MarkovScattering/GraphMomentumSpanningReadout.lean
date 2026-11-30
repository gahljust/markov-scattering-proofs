import MarkovScattering.GraphMomentumSpanningSplit

/-! Transport the finite Markov readout along the embedded routing
certificate, keeping all original edge labels and supplied local weights. -/

namespace MarkovScattering.GraphMomentum

open EdgeJobs

noncomputable section

variable {n : ℕ} {E K : Type*} [Fintype E] [DecidableEq E]
  [AddCommGroup K] [Fintype K] [DecidableEq K]
  {G : Network (n+1) E}

namespace EmbeddedTree

variable (T : EmbeddedTree G n)

/-- A joint function of the original momenta may be summed over independent
unused-edge coordinates, without introducing weights on the tree. -/
theorem constrained_sum_by_chords (x : Fin (n+1) → K) (hx : ∑ v, x v = 0)
    (weight : (E → K) → ℂ) :
    (∑ q : E → K, if incidenceDivergence G.source G.target q = x then weight q else 0) =
      ∑ r : T.Chord → K, weight (T.restoreFlow x r) := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  apply Fintype.sum_equiv (T.fiberEquiv x hx)
  intro q
  change weight q.1 = weight (T.restoreFlow x (T.flowCoordinates q.1).2)
  rw [T.restore_coordinates q.1 x q.2]

/-- The Markov terminal readout of the original oriented network equals
the loop-only sum supplied by its spanning certificate. -/
theorem network_readout_with_certificate (x : Fin (n+1) → K) (hx : ∑ v, x v = 0)
    (w : E → K → ℂ) :
    labelledReadout (fun e => incidence (G.source e) (G.target e)) w x =
      ∑ r : T.Chord → K, ∏ e, w e (T.restoreFlow x r e) := by
  rw [labelledReadout_eq, flowSum]
  exact T.constrained_sum_by_chords x hx (fun q => ∏ e, w e (q e))

end EmbeddedTree

/-- Every finite preconnected network admits the loop-only evaluation.
The exact number of summation indices is its edge count minus its
vertex count plus one. -/
theorem connected_network_readout_by_chords (hG : G.graph.Preconnected)
    (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) (w : E → K → ℂ) :
    let T := spanningTree G hG
    Fintype.card T.Chord = Fintype.card E - n ∧
      labelledReadout (fun e => incidence (G.source e) (G.target e)) w x =
        ∑ r : T.Chord → K, ∏ e, w e (T.restoreFlow x r e) := by
  dsimp only
  exact ⟨(spanningTree G hG).chord_card,
    (spanningTree G hG).network_readout_with_certificate x hx w⟩

end

end MarkovScattering.GraphMomentum
