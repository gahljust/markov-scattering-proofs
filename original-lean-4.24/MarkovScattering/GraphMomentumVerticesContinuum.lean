import MarkovScattering.GraphMomentumVerticesIndexed
import MarkovScattering.GraphMomentumContinuum

namespace MarkovScattering.GraphMomentum.RoutingTree

noncomputable section

open Filter Topology

variable {n : ℕ} {C D K : Type*} [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [AddCommGroup K]

abbrev fullSource (T : RoutingTree n) (s : C → Fin (n+1)) : Fin n ⊕ C → Fin (n+1) :=
  Sum.elim T.source s

abbrev fullTarget (T : RoutingTree n) (t : C → Fin (n+1)) : Fin n ⊕ C → Fin (n+1) :=
  Sum.elim T.target t

def routedFlows (T : RoutingTree n) (s t : C → Fin (n+1)) (x : Fin (n+1) → K)
    (r : C → K) : Fin n ⊕ C → K :=
  Sum.elim (T.route (x-chordBalance s t r)) r

theorem registeredReadout_eq_loops [Fintype K] [DecidableEq K]
    (T : RoutingTree n) (s t : C → Fin (n+1)) (w : Fin n ⊕ C → K → ℂ)
    (g : VertexFactors (T.fullSource s) (T.fullTarget t) K)
    (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) :
    registeredReadout (T.fullSource s) (T.fullTarget t) w g x =
      ∑ r : C → K, (∏ e, w e (T.routedFlows s t x r e)) *
        ∏ v, g v (x v) (signedEnds (T.fullSource s) (T.fullTarget t) (T.routedFlows s t x r) v) := by
  rw [registeredReadout_eq_constrainedVertexSum,constrainedVertexSum,
    ← (Equiv.sumArrowEquivProdArrow (Fin n) C K).symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  let F (q : Fin n → K) (r : C → K) : ℂ :=
    (∏ e, w e (Sum.elim q r e)) *
      ∏ v, g v (x v) (signedEnds (T.fullSource s) (T.fullTarget t) (Sum.elim q r) v)
  apply Eq.trans _ (T.eliminate (chordBalance s t) F x hx (chordBalance_conserves s t))
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_sum_type,T.divergence_eq_incidence]
  rfl

abbrev ContinuousVertexFactors (T : RoutingTree n) (s t : C → Fin (n+1)) (D : Type*) :=
  ∀ v, C(UnitAddTorus D × (IncidentEnds (T.fullSource s) (T.fullTarget t) v → UnitAddTorus D),ℂ)

/-- The independently routed continuum integrand with a continuous local
tensor on the incident end momenta and external injection at each vertex. -/
def vertexLoopIntegrand (T : RoutingTree n) (s t : C → Fin (n+1))
    (w : Fin n ⊕ C → C(UnitAddTorus D,ℂ)) (g : ContinuousVertexFactors T s t D)
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) :
    C(UnitAddTorus (C × D),ℂ) where
  toFun r :=
    let q := T.routedFlows s t x.1 (fun j a => r (j,a))
    (∏ e, w e (q e)) * ∏ v, g v (x.1 v, signedEnds (T.fullSource s) (T.fullTarget t) q v)
  continuous_toFun := by
    have hc : Continuous (fun r : UnitAddTorus (C × D) => fun (j : C) (a : D) => r (j,a)) := by
      fun_prop
    have hq (e : Fin n ⊕ C) :
        Continuous (fun r : UnitAddTorus (C × D) => T.routedFlows s t x.1 (fun j a => r (j,a)) e) := by
      cases e with
      | inl i =>
        exact (T.route_continuous i).comp (continuous_const.sub ((chord_continuous s t).comp hc))
      | inr j => exact (continuous_apply j).comp hc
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

def shiftFlow (T : RoutingTree n) (x : Fin (n+1) → K) : Fin n ⊕ C → K :=
  Sum.elim (T.route x) (fun _ => 0)

/-- The finite chain still samples its edge momenta independently. A fixed
external routing shifts local edge and vertex functions before evaluation. -/
def sampledVertexGraph (k : ℕ) (T : RoutingTree n) (s t : C → Fin (n+1))
    (w : Fin n ⊕ C → C(UnitAddTorus D,ℂ)) (g : ContinuousVertexFactors T s t D)
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) : ℂ :=
  registeredReadout (T.fullSource s) (T.fullTarget t)
    (fun e q => w e (T.shiftFlow x.1 e + gridMap k q))
    (fun v _ ends => g v (x.1 v, fun flag =>
      signedEnds (T.fullSource s) (T.fullTarget t) (T.shiftFlow x.1) v flag + gridMap k (ends flag)))
    (0 : Fin (n+1) → D → ZMod (k+1)) / (Fintype.card (C × D → ZMod (k+1)) : ℂ)

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
private theorem routedFlows_grid (k : ℕ) (T : RoutingTree n) (s t : C → Fin (n+1))
    (x : Fin (n+1) → UnitAddTorus D) (r : C → D → ZMod (k+1)) (e : Fin n ⊕ C) :
    T.routedFlows s t x (fun j => gridMap k (r j)) e =
      T.shiftFlow x e + gridMap k (T.routedFlows s t 0 r e) := by
  let f := gridMap (D := D) k
  have he : x-chordBalance s t (fun j => f (r j)) =
      x + (fun v => f ((-chordBalance s t r) v)) := by
    rw [chordBalance_map]
    funext v
    simp [sub_eq_add_neg]
  have hr : T.route (x - chordBalance s t (fun j => f (r j))) =
      fun i => T.route x i + f (T.route (-chordBalance s t r) i) := by
    rw [he,route_add,route_map]
    rfl
  cases e with
  | inl i => simpa [routedFlows,shiftFlow,f] using congrFun hr i
  | inr j => simp [routedFlows,shiftFlow]

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
private theorem signedEnds_grid (k : ℕ) (T : RoutingTree n) (s t : C → Fin (n+1))
    (x : Fin (n+1) → UnitAddTorus D) (r : C → D → ZMod (k+1)) (v : Fin (n+1))
    (flag : IncidentEnds (T.fullSource s) (T.fullTarget t) v) :
    signedEnds (T.fullSource s) (T.fullTarget t)
      (T.routedFlows s t x (fun j => gridMap k (r j))) v flag =
      signedEnds (T.fullSource s) (T.fullTarget t) (T.shiftFlow x) v flag +
        gridMap k (signedEnds (T.fullSource s) (T.fullTarget t) (T.routedFlows s t 0 r) v flag) := by
  cases h : flag.val.2
  · simp only [signedEnds,h,Bool.false_eq_true,if_false,routedFlows_grid,neg_add_rev,map_neg]
    exact add_comm _ _
  · simp [signedEnds,h,routedFlows_grid]

theorem sampledVertexGraph_eq_average (k : ℕ) (T : RoutingTree n) (s t : C → Fin (n+1))
    (w : Fin n ⊕ C → C(UnitAddTorus D,ℂ)) (g : ContinuousVertexFactors T s t D)
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) :
    sampledVertexGraph k T s t w g x = Grid.average k (T.vertexLoopIntegrand s t w g x) := by
  unfold sampledVertexGraph Grid.average
  rw [T.registeredReadout_eq_loops _ _ _ _ _ (by simp)]
  congr 1
  rw [← (Equiv.curry C D (ZMod (k+1))).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  let r := (Equiv.curry C D (ZMod (k+1))) q
  change
    (∏ e, w e (T.shiftFlow x.1 e + gridMap k (T.routedFlows s t 0 r e))) *
      (∏ v, g v (x.1 v, fun flag => signedEnds (T.fullSource s) (T.fullTarget t) (T.shiftFlow x.1) v flag +
        gridMap k (signedEnds (T.fullSource s) (T.fullTarget t) (T.routedFlows s t 0 r) v flag))) =
    (∏ e, w e (T.routedFlows s t x.1 (fun j => gridMap k (r j)) e)) *
      ∏ v, g v (x.1 v, signedEnds (T.fullSource s) (T.fullTarget t)
        (T.routedFlows s t x.1 (fun j => gridMap k (r j))) v)
  congr 1
  · exact Finset.prod_congr rfl (fun e _ => congrArg (w e) (T.routedFlows_grid k s t x.1 r e).symm)
  · apply Finset.prod_congr rfl
    intro v _
    congr 2
    funext flag
    exact (T.signedEnds_grid k s t x.1 r v flag).symm

/-- The normalized finite vertex readouts converge to the Haar loop integral
for every continuous vertex tensor and propagator on the compact torus. -/
theorem sampledVertexGraph_tendsto (T : RoutingTree n) (s t : C → Fin (n+1))
    (w : Fin n ⊕ C → C(UnitAddTorus D,ℂ)) (g : ContinuousVertexFactors T s t D)
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) :
    Tendsto (fun k => sampledVertexGraph k T s t w g x) atTop
      (𝓝 (Grid.haar (T.vertexLoopIntegrand s t w g x))) := by
  simp_rw [sampledVertexGraph_eq_average]
  exact Grid.average_tendsto _

end

end MarkovScattering.GraphMomentum.RoutingTree
