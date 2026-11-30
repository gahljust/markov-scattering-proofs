import MarkovScattering.GraphMomentumVerticesIndexedContinuum
import MarkovScattering.GraphMomentumVerticesLoops

namespace MarkovScattering.GraphMomentum

noncomputable section

open Filter Topology MeasureTheory

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {n : ℕ} {E D L : Type*} [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] {G : EdgeJobs.Network (n+1) E}

namespace EmbeddedTree

variable (T : EmbeddedTree G n)

private theorem restore_tree {K : Type*} [AddCommGroup K]
    (x : Fin (n+1) → K) (r : T.Chord → K) (i : Fin n) :
    T.restoreFlow x r (T.edge i) =
      T.align i (T.tree.route (T.pullBalance x -
        RoutingTree.chordBalance T.chordSource T.chordTarget r) i) := by
  have h := congrArg (fun p : (Fin n → K) × (T.Chord → K) => p.1 i)
    (T.flowCoordinates.apply_symm_apply
      (T.tree.route (T.pullBalance x -
        RoutingTree.chordBalance T.chordSource T.chordTarget r), r))
  change T.align i (T.restoreFlow x r (T.edge i)) =
    T.tree.route (T.pullBalance x - RoutingTree.chordBalance T.chordSource T.chordTarget r) i at h
  rw [← h]
  simp only [align]
  split <;> simp

private theorem restore_chord {K : Type*} [AddCommGroup K]
    (x : Fin (n+1) → K) (r : T.Chord → K) (c : T.Chord) :
    T.restoreFlow x r c.val = r c := by
  exact congrArg (fun p : (Fin n → K) × (T.Chord → K) => p.2 c)
    (T.flowCoordinates.apply_symm_apply
      (T.tree.route (T.pullBalance x -
        RoutingTree.chordBalance T.chordSource T.chordTarget r), r))

private theorem restoreFlow_continuous {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (x : Fin (n+1) → K) (e : E) :
    Continuous (fun r : T.Chord → K => T.restoreFlow x r e) := by
  obtain ⟨a,rfl⟩ := T.edgeEquiv.surjective e
  cases a with
  | inr j =>
    simpa only [edgeEquiv_inr,restore_chord] using (continuous_apply j (A := fun _ => K))
  | inl i =>
    simp only [edgeEquiv_inl,restore_tree,align]
    have h : Continuous (fun r : T.Chord → K => T.tree.route (T.pullBalance x -
        RoutingTree.chordBalance T.chordSource T.chordTarget r) i) :=
      (T.tree.route_continuous i).comp (continuous_const.sub
        (RoutingTree.chord_continuous T.chordSource T.chordTarget))
    split
    · exact h
    · exact h.neg

end EmbeddedTree

omit [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] in
private theorem incidence_grid (k : ℕ) (a b : Fin (n+1)) (q : D → ZMod (k+1)) (v : Fin (n+1)) :
    incidence a b (RoutingTree.gridMap k q) v =
      RoutingTree.gridMap k (incidence a b q v) := by
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp [incidence,ha,hb]

omit [DecidableEq E] [Fintype D] [DecidableEq D] in
private theorem divergence_shift_grid (k : ℕ) (shift : E → UnitAddTorus D)
    (q : E → D → ZMod (k+1)) :
    incidenceDivergence G.source G.target (fun e => shift e + RoutingTree.gridMap k (q e)) =
      incidenceDivergence G.source G.target shift +
        fun v => RoutingTree.gridMap k (incidenceDivergence G.source G.target q v) := by
  funext v
  simp only [incidenceDivergence,Finset.sum_apply,Pi.add_apply,map_sum,← incidence_grid]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : G.source e = v <;> by_cases ht : G.target e = v <;> simp [incidence,hs,ht,add_comm]

namespace EmbeddedTree

variable (T : EmbeddedTree G n)

omit [Fintype D] [DecidableEq D] in
private theorem restore_shift_grid (k : ℕ) (shift : E → UnitAddTorus D)
    (r : T.Chord → D → ZMod (k+1)) :
    T.restoreFlow (incidenceDivergence G.source G.target shift)
      (fun c => shift c.val + RoutingTree.gridMap k (r c)) =
      fun e => shift e + RoutingTree.gridMap k (T.restoreFlow 0 r e) := by
  let q (e : E) := shift e + RoutingTree.gridMap k (T.restoreFlow 0 r e)
  have hq : incidenceDivergence G.source G.target q = incidenceDivergence G.source G.target shift := by
    rw [show q = _ from rfl,divergence_shift_grid,T.restore_divergence 0 (by simp)]
    funext v
    simp only [Pi.add_apply,Pi.zero_apply,map_zero,add_zero]
  have hr : (T.flowCoordinates q).2 = fun c => shift c.val + RoutingTree.gridMap k (r c) := by
    funext c
    rw [T.flowCoordinates_chords]
    exact congrArg (fun z => shift c.val + RoutingTree.gridMap k z) (T.restore_chord 0 r c)
  rw [← hr]
  exact
    T.restore_coordinates q (incidenceDivergence G.source G.target shift) hq

end EmbeddedTree

abbrev NetworkContinuousVertices (G : EdgeJobs.Network (n+1) E) (D : Type*) :=
  ∀ v, C(UnitAddTorus D × (IncidentEnds G.source G.target v → UnitAddTorus D),ℂ)

/-- The normalized chain is formed in the original graph labels. Its fixed
particular flow controls the external injection, and the sampled flow is
constrained to have zero divergence. No spanning tree enters the chain. -/
def sampledEmbeddedVertexGraph (k : ℕ) (G : EdgeJobs.Network (n+1) E)
    (w : E → C(UnitAddTorus D,ℂ)) (g : NetworkContinuousVertices G D)
    (shift : E → UnitAddTorus D) : ℂ :=
  registeredReadout G.source G.target
    (fun e q => w e (shift e + RoutingTree.gridMap k q))
    (fun v _ ends => g v (incidenceDivergence G.source G.target shift v, fun flag =>
      signedEnds G.source G.target shift v flag + RoutingTree.gridMap k (ends flag)))
    (0 : Fin (n+1) → D → ZMod (k+1)) /
      ((k+1 : ℕ) : ℂ)^((Fintype.card E - n) * Fintype.card D)

namespace EmbeddedTree

variable (T : EmbeddedTree G n)

/-- Route the original graph in any embedded tree's chord coordinates. -/
def embeddedVertexLoopIntegrand (w : E → C(UnitAddTorus D,ℂ))
    (g : NetworkContinuousVertices G D) (x : Fin (n+1) → UnitAddTorus D) :
    C(UnitAddTorus (T.Chord × D),ℂ) where
  toFun r :=
    let q := T.restoreFlow x (fun j a => r (j,a))
    (∏ e, w e (q e)) * ∏ v, g v (x v, signedEnds G.source G.target q v)
  continuous_toFun := by
    have hc : Continuous (fun r : UnitAddTorus (T.Chord × D) => fun (j : T.Chord) (a : D) => r (j,a)) := by
      fun_prop
    have hq (e : E) :
        Continuous (fun r : UnitAddTorus (T.Chord × D) => T.restoreFlow x (fun j a => r (j,a)) e) :=
      (T.restoreFlow_continuous x e).comp hc
    apply Continuous.mul
    · exact continuous_finset_prod _ (fun e _ => (w e).continuous.comp (hq e))
    · apply continuous_finset_prod
      intro v _
      apply (g v).continuous.comp
      apply continuous_const.prodMk
      apply continuous_pi
      intro flag
      cases h : flag.val.2
      · simpa [signedEnds,h] using (hq flag.val.1).neg
      · simpa [signedEnds,h] using hq flag.val.1

def translateChordIntegrand (f : C(UnitAddTorus (T.Chord × D),ℂ))
    (shift : E → UnitAddTorus D) : C(UnitAddTorus (T.Chord × D),ℂ) :=
  f.comp ⟨fun r => (fun i => shift i.1.val i.2) + r,continuous_const.add continuous_id⟩

theorem sampledEmbeddedVertexGraph_eq_average (k : ℕ)
    (w : E → C(UnitAddTorus D,ℂ)) (g : NetworkContinuousVertices G D)
    (shift : E → UnitAddTorus D) :
    sampledEmbeddedVertexGraph k G w g shift =
      Grid.average k (T.translateChordIntegrand
        (T.embeddedVertexLoopIntegrand w g (incidenceDivergence G.source G.target shift)) shift) := by
  unfold sampledEmbeddedVertexGraph Grid.average
  rw [T.registeredReadout_eq_chord_vertex_sum _ _ _ (by simp)]
  have hc : (Fintype.card (T.Chord × D → ZMod (k+1)) : ℂ) =
      ((k+1 : ℕ) : ℂ)^((Fintype.card E - n) * Fintype.card D) := by
    rw [Fintype.card_fun,Fintype.card_prod,T.chord_card,ZMod.card,Nat.cast_pow]
  rw [hc]
  congr 1
  rw [← (Equiv.curry T.Chord D (ZMod (k+1))).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  let r := (Equiv.curry T.Chord D (ZMod (k+1))) q
  let f := RoutingTree.gridMap (D := D) k
  let x := incidenceDivergence G.source G.target shift
  let p := T.restoreFlow 0 r
  change (∏ e, w e (shift e + f (p e))) * (∏ v, g v (x v, fun flag =>
    signedEnds G.source G.target shift v flag + f (signedEnds G.source G.target p v flag))) =
      (∏ e, w e (T.restoreFlow x (fun c => shift c.val + f (r c)) e)) *
        ∏ v, g v (x v, signedEnds G.source G.target (T.restoreFlow x (fun c => shift c.val + f (r c))) v)
  rw [T.restore_shift_grid]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  congr 2
  funext flag
  cases h : flag.val.2
  · simp [signedEnds,h,add_comm,f,p]
  · simp [signedEnds,h,f,p]

omit [DecidableEq D] in
theorem haar_translateChordIntegrand (f : C(UnitAddTorus (T.Chord × D),ℂ))
    (shift : E → UnitAddTorus D) :
    Grid.haar (T.translateChordIntegrand f shift) = Grid.haar f := by
  exact integral_add_left_eq_self (fun r => f r) (fun i => shift i.1.val i.2)

/-- The chain formed solely from the original graph converges to its loop
integral in any embedded spanning tree coordinates. -/
theorem sampledEmbeddedVertexGraph_tendsto
    (w : E → C(UnitAddTorus D,ℂ)) (g : NetworkContinuousVertices G D)
    (shift : E → UnitAddTorus D) :
    Tendsto (fun k => sampledEmbeddedVertexGraph k G w g shift) atTop
      (𝓝 (Grid.haar (T.embeddedVertexLoopIntegrand w g
        (incidenceDivergence G.source G.target shift)))) := by
  simp_rw [T.sampledEmbeddedVertexGraph_eq_average]
  rw [← T.haar_translateChordIntegrand _ shift]
  exact Grid.average_tendsto _

/-- The normalized compact loop integral depends on the graph and the
external injections, and is independent of the chosen spanning tree. -/
theorem embeddedVertexLoopIntegral_tree_independent (U : EmbeddedTree G n)
    (w : E → C(UnitAddTorus D,ℂ)) (g : NetworkContinuousVertices G D)
    (x : Fin (n+1) → UnitAddTorus D) (hx : ∑ v, x v = 0) :
    Grid.haar (T.embeddedVertexLoopIntegrand w g x) =
      Grid.haar (U.embeddedVertexLoopIntegrand w g x) := by
  let shift := T.restoreFlow x 0
  have h : incidenceDivergence G.source G.target shift = x := T.restore_divergence x hx 0
  have hT := T.sampledEmbeddedVertexGraph_tendsto w g shift
  have hU := U.sampledEmbeddedVertexGraph_tendsto w g shift
  rw [h] at hT hU
  exact tendsto_nhds_unique hT hU

end EmbeddedTree
end
end MarkovScattering.GraphMomentum
