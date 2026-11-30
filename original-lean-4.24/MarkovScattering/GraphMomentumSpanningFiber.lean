import MarkovScattering.GraphMomentumSpanning
import MarkovScattering.GraphMomentumLoops

/-! The embedded routing certificate identifies each momentum fiber with
one freely assignable abelian group momentum per unused edge. -/

namespace MarkovScattering.GraphMomentum

open EdgeJobs

variable {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [AddCommGroup K]

def incidenceDivergence (s t : E → V) (q : E → K) : V → K :=
  ∑ e, incidence (s e) (t e) (q e)

theorem incidenceDivergence_balanced (s t : E → V) (q : E → K) :
    ∑ v, incidenceDivergence s t q v = 0 := by
  simp only [incidenceDivergence, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [incidence_conserves, Finset.sum_const_zero]

omit [Fintype V] in
theorem incidence_reverse (s t : V) (q : K) :
    incidence t s q = incidence s t (-q) := by
  funext v
  by_cases hs : s = v <;> by_cases ht : t = v <;> simp [incidence, hs, ht]

namespace RoutingTree

theorem source_ne_target {n : ℕ} (T : RoutingTree n) (i : Fin n) : T.source i ≠ T.target i := by
  induction T with
  | root => exact Fin.elim0 i
  | attach T p ih =>
    cases i using Fin.cases with
    | zero => simp [source, target]
    | succ i => simpa [source, target] using ih i

end RoutingTree

namespace EmbeddedTree

variable {n : ℕ} {G : Network (n+1) E} [DecidableEq E] (T : EmbeddedTree G n)

def treeEdges : Finset E := Finset.univ.image T.edge

abbrev Chord := {e : E // e ∉ T.treeEdges}

noncomputable def usedEdgeEquiv : Fin n ≃ {e : E // e ∈ T.treeEdges} :=
  Equiv.ofBijective (fun i => ⟨T.edge i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ eq => T.edge.injective (congrArg Subtype.val eq),
      fun e => by
        obtain ⟨i, _, eq⟩ := Finset.mem_image.1 e.2
        exact ⟨i, Subtype.ext eq⟩⟩

noncomputable def edgeEquiv : Fin n ⊕ T.Chord ≃ E :=
  (Equiv.sumCongr T.usedEdgeEquiv (Equiv.refl T.Chord)).trans
    (Equiv.sumCompl fun e => e ∈ T.treeEdges)

omit [Fintype E] in
@[simp] theorem edgeEquiv_inl (i : Fin n) : T.edgeEquiv (.inl i) = T.edge i := rfl

omit [Fintype E] in
@[simp] theorem edgeEquiv_inr (c : T.Chord) : T.edgeEquiv (.inr c) = c.1 := rfl

theorem chord_card : Fintype.card T.Chord = Fintype.card E - n := by
  have h := Fintype.card_congr T.edgeEquiv
  rw [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- The original orientation on each tree edge is applied by a sign change.
Unused edges keep their original orientation. -/
def align (i : Fin n) (q : K) : K :=
  if G.source (T.edge i) = T.vertex (T.tree.source i) then q else -q

def alignEquiv (i : Fin n) : K ≃ K where
  toFun := T.align i
  invFun := T.align i
  left_inv := by intro q; unfold align; split <;> simp
  right_inv := by intro q; unfold align; split <;> simp

noncomputable def flowCoordinates : (E → K) ≃ ((Fin n → K) × (T.Chord → K)) :=
  ((T.edgeEquiv.symm.arrowCongr (Equiv.refl K)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) T.Chord K)).trans
    (Equiv.prodCongr (Equiv.piCongrRight fun i => T.alignEquiv i) (Equiv.refl _))

omit [Fintype E] in
@[simp] theorem flowCoordinates_tree (q : E → K) (i : Fin n) :
    (T.flowCoordinates q).1 i = T.align i (q (T.edge i)) := rfl

omit [Fintype E] in
@[simp] theorem flowCoordinates_chords (q : E → K) (c : T.Chord) :
    (T.flowCoordinates q).2 c = q c.1 := rfl

noncomputable def chordSource (c : T.Chord) : Fin (n+1) := T.vertexEquiv.symm (G.source c.1)
noncomputable def chordTarget (c : T.Chord) : Fin (n+1) := T.vertexEquiv.symm (G.target c.1)

omit [Fintype E] [DecidableEq E] in
theorem pull_incidence (s t : Fin (n+1)) (q : K) (v : Fin (n+1)) :
    incidence s t q (T.vertex v) =
      incidence (T.vertexEquiv.symm s) (T.vertexEquiv.symm t) q v := by
  have hs : T.vertexEquiv.symm s = v ↔ s = T.vertex v := T.vertexEquiv.symm_apply_eq
  have ht : T.vertexEquiv.symm t = v ↔ t = T.vertex v := T.vertexEquiv.symm_apply_eq
  simp only [incidence, hs, ht]

omit [Fintype E] [DecidableEq E] in
theorem pull_tree_incidence (i : Fin n) (q : K) (v : Fin (n+1)) :
    incidence (G.source (T.edge i)) (G.target (T.edge i)) q (T.vertex v) =
      incidence (T.tree.source i) (T.tree.target i) (T.align i q) v := by
  rcases T.endpoints i with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · simp [align, hs, ht, incidence, T.vertex.injective.eq_iff]
  · have hn : G.source (T.edge i) ≠ T.vertex (T.tree.source i) := by
      rw [hs]
      exact fun eq => (T.tree.source_ne_target i) (T.vertex.injective eq).symm
    rw [hs, ht, align, if_neg hn]
    have he := congrFun (incidence_reverse (T.tree.source i) (T.tree.target i) q) v
    simpa only [incidence, T.vertex.injective.eq_iff] using he

theorem divergence_in_coordinates (q : E → K) :
    (fun v => incidenceDivergence G.source G.target q (T.vertex v)) =
      T.tree.divergence (T.flowCoordinates q).1 +
        RoutingTree.chordBalance T.chordSource T.chordTarget (T.flowCoordinates q).2 := by
  funext v
  unfold incidenceDivergence
  rw [Finset.sum_apply, ← T.edgeEquiv.sum_comp]
  rw [Fintype.sum_sum_type, Pi.add_apply, T.tree.divergence_eq_incidence,
    RoutingTree.chordBalance, Finset.sum_apply, Finset.sum_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact T.pull_tree_incidence i (q (T.edge i)) v
  · apply Finset.sum_congr rfl
    intro c _
    exact T.pull_incidence (G.source c.1) (G.target c.1) (q c.1) v

def pullBalance (x : Fin (n+1) → K) : Fin (n+1) → K :=
  fun v => x (T.vertex v)

omit [Fintype E] [DecidableEq E] [AddCommGroup K] in
theorem pullBalance_injective : Function.Injective (T.pullBalance (K := K)) := by
  intro x y h
  funext a
  obtain ⟨v, rfl⟩ := T.vertexEquiv.surjective a
  exact congrFun h v

omit [Fintype E] [DecidableEq E] in
theorem pullBalance_balanced (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) :
    ∑ v, T.pullBalance x v = 0 := by
  exact (T.vertexEquiv.sum_comp x).trans hx

noncomputable def restoreFlow (x : Fin (n+1) → K) (r : T.Chord → K) : E → K :=
  T.flowCoordinates.symm
    (T.tree.route (T.pullBalance x - RoutingTree.chordBalance T.chordSource T.chordTarget r), r)

theorem restore_divergence (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) (r : T.Chord → K) :
    incidenceDivergence G.source G.target (T.restoreFlow x r) = x := by
  apply T.pullBalance_injective
  change (fun v => incidenceDivergence G.source G.target (T.restoreFlow x r) (T.vertex v)) = _
  rw [T.divergence_in_coordinates, restoreFlow, Equiv.apply_symm_apply]
  have hsum : ∑ v, (T.pullBalance x - RoutingTree.chordBalance T.chordSource T.chordTarget r) v = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, T.pullBalance_balanced x hx,
      RoutingTree.chordBalance_conserves, sub_zero]
  rw [T.tree.divergence_route _ hsum, sub_add_cancel]

theorem restore_coordinates (q : E → K) (x : Fin (n+1) → K)
    (hq : incidenceDivergence G.source G.target q = x) :
    T.restoreFlow x (T.flowCoordinates q).2 = q := by
  apply T.flowCoordinates.injective
  rw [restoreFlow, Equiv.apply_symm_apply]
  have h := T.divergence_in_coordinates q
  rw [hq] at h
  have he : T.tree.divergence (T.flowCoordinates q).1 =
      T.pullBalance x - RoutingTree.chordBalance T.chordSource T.chordTarget (T.flowCoordinates q).2 :=
    eq_sub_iff_add_eq.mpr h.symm
  rw [← he, T.tree.route_divergence]

/-- Assigning momenta to the unused original edges is a bijective
coordinate system for every balanced affine fiber. -/
noncomputable def fiberEquiv (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) :
    {q : E → K // incidenceDivergence G.source G.target q = x} ≃ (T.Chord → K) where
  toFun q := (T.flowCoordinates q.1).2
  invFun r := ⟨T.restoreFlow x r, T.restore_divergence x hx r⟩
  left_inv q := Subtype.ext (T.restore_coordinates q.1 x q.2)
  right_inv r := by simp [restoreFlow]

theorem fiber_card [Fintype K] [DecidableEq K] (T : EmbeddedTree G n) (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) :
    Fintype.card {q : E → K // incidenceDivergence G.source G.target q = x} =
      Fintype.card K ^ (Fintype.card E - n) := by
  rw [Fintype.card_congr (T.fiberEquiv x hx), Fintype.card_fun, T.chord_card]

end EmbeddedTree

variable {m : ℕ} {G : Network m E} [DecidableEq E]

/-- The oriented incidence map of any nonempty connected network
has image exactly the zero-sum vertex injections. -/
theorem network_divergence_image (nonempty : 0 < m) (hG : G.graph.Preconnected) (x : Fin m → K) :
    (∃ q : E → K, incidenceDivergence G.source G.target q = x) ↔ ∑ v, x v = 0 := by
  cases m with
  | zero => omega
  | succ n =>
    constructor
    · rintro ⟨q, rfl⟩
      exact incidenceDivergence_balanced _ _ _
    · intro hx
      let T := spanningTree G hG
      exact ⟨T.restoreFlow x 0, T.restore_divergence x hx 0⟩

/-- The momentum fiber size depends only on the cycle rank and the order
of the coefficient group, including loops and parallel lines. -/
theorem network_balanced_fiber_card [Fintype K] [DecidableEq K] (nonempty : 0 < m)
    (hG : G.graph.Preconnected) (x : Fin m → K) (hx : ∑ v, x v = 0) :
    Fintype.card {q : E → K // incidenceDivergence G.source G.target q = x} =
      Fintype.card K ^ (Fintype.card E - (m-1)) := by
  cases m with
  | zero => omega
  | succ n =>
    simpa using (spanningTree G hG).fiber_card x hx


end MarkovScattering.GraphMomentum
