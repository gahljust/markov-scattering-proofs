import MarkovScattering.GraphMomentumLoops
import MarkovScattering.GraphMomentumGrid

/-! Finite positive Markov experiments converge to the loop integral of a
graph on a compact momentum torus. Edge functions are continuous, momenta
are conserved, and any finite momentum dimension and loop number are allowed. -/

namespace MarkovScattering.GraphMomentum.RoutingTree
noncomputable section
open Filter Topology
variable {n : ℕ} {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem route_continuous {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (T : RoutingTree n) (i : Fin n) :
    Continuous (fun x : Fin (n+1) → K => T.route x i) := by
  induction T with
  | root => exact Fin.elim0 i
  | attach T p ih =>
    cases i using Fin.cases with
    | zero => exact continuous_apply 0
    | succ i =>
      simp only [route,Fin.cons_succ]
      apply (ih i).comp
      apply continuous_pi
      intro v
      by_cases h : v=p <;> simp [h] <;> fun_prop

omit [DecidableEq C] in
theorem chord_continuous {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (s t : C → Fin (n+1)) :
    Continuous (fun r : C → K => chordBalance s t r) := by
  apply continuous_pi
  intro v
  simp only [chordBalance,Finset.sum_apply]
  apply continuous_finset_sum
  intro i _
  by_cases hs : s i=v <;> by_cases ht : t i=v <;> simp [incidence,hs,ht] <;> fun_prop

/-- Frequencies are periodic in each component. The product uses the unique
conserved tree routing and one free D-dimensional momentum per chord. -/
def loopIntegrand (T : RoutingTree n) (s t : C → Fin (n+1)) (wt : Fin n → C(UnitAddTorus D,ℂ))
    (wc : C → C(UnitAddTorus D,ℂ)) (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) :
    C(UnitAddTorus (C × D),ℂ) where
  toFun r :=
    (∏ i, wt i (T.route (x.1 - chordBalance s t (fun j a => r (j,a))) i)) *
    ∏ j, wc j (fun a => r (j,a))
  continuous_toFun := by
    have hc : Continuous (fun r : UnitAddTorus (C × D) => fun (j : C) (a : D) => r (j,a)) := by
      fun_prop
    apply Continuous.mul
    · apply continuous_finset_prod
      intro i _
      exact (wt i).continuous.comp ((T.route_continuous i).comp
        (continuous_const.sub ((chord_continuous s t).comp hc)))
    · apply continuous_finset_prod
      intro j _
      apply (wc j).continuous.comp
      exact continuous_pi (fun a => continuous_apply (j,a))

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
/-- Conservation holds for every individual momentum assignment in the continuum integral. -/
theorem integrand_conservation (T : RoutingTree n) (s t : C → Fin (n+1))
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) (r : C → UnitAddTorus D) :
    T.divergence (T.route (x.1-chordBalance s t r)) + chordBalance s t r = x.1 := by
  rw [T.divergence_route,sub_add_cancel]
  simp [Finset.sum_sub_distrib,x.2,chordBalance_conserves]

def gridMap (k : ℕ) : (D → ZMod (k+1)) →+ UnitAddTorus D where
  toFun q a := ZMod.toAddCircle (q a)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- A finite Markov observation, normalized by the number of loop assignments.
Fixed external momenta enter as shifts of the individual tree propagators. -/
def sampledGraph (k : ℕ) (T : RoutingTree n) (s t : C → Fin (n+1))
    (wt : Fin n → C(UnitAddTorus D,ℂ)) (wc : C → C(UnitAddTorus D,ℂ))
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) : ℂ :=
  T.graphReadout s t (fun i q => wt i (T.route x.1 i + gridMap k q))
      (fun i q => wc i (gridMap k q)) (0 : Fin (n+1) → D → ZMod (k+1)) /
    (Fintype.card (C × D → ZMod (k+1)) : ℂ)

theorem sampledGraph_eq_average (k : ℕ) (T : RoutingTree n) (s t : C → Fin (n+1))
    (wt : Fin n → C(UnitAddTorus D,ℂ)) (wc : C → C(UnitAddTorus D,ℂ))
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) :
    sampledGraph k T s t wt wc x = Grid.average k (T.loopIntegrand s t wt wc x) := by
  unfold sampledGraph Grid.average
  rw [T.graphReadout_eq_loops _ _ _ _ _ (by simp)]
  congr 1
  rw [← (Equiv.curry C D (ZMod (k+1))).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  let r := (Equiv.curry C D (ZMod (k+1))) q
  let f := gridMap (D := D) k
  have he : x.1-chordBalance s t (fun j => f (r j)) =
      x.1 + (fun v => f ((-chordBalance s t r) v)) := by
    rw [chordBalance_map]
    funext v
    simp [sub_eq_add_neg]
  have hr : T.route (x.1 - chordBalance s t (fun j => f (r j))) =
      fun i => T.route x.1 i + f (T.route (-chordBalance s t r) i) := by
    rw [he,route_add,route_map]
    rfl
  change (∏ i, wt i (T.route x.1 i + f (T.route (0-chordBalance s t r) i))) * (∏ j, wc j (f (r j))) =
    (∏ i, wt i (T.route (x.1-chordBalance s t (fun j => f (r j))) i)) * ∏ j, wc j (f (r j))
  rw [hr,zero_sub]

/-- For any fixed graph, number of momentum components, conserved external
momenta and continuous propagators, the normalized finite Markov experiments
converge to the independently defined continuum loop integral on the torus. -/
theorem sampledGraph_tendsto (T : RoutingTree n) (s t : C → Fin (n+1))
    (wt : Fin n → C(UnitAddTorus D,ℂ)) (wc : C → C(UnitAddTorus D,ℂ))
    (x : {z : Fin (n+1) → UnitAddTorus D // ∑ v, z v = 0}) :
    Tendsto (fun k => sampledGraph k T s t wt wc x) atTop
      (𝓝 (Grid.haar (T.loopIntegrand s t wt wc x))) := by
  simp_rw [sampledGraph_eq_average]
  exact Grid.average_tendsto _

end
end MarkovScattering.GraphMomentum.RoutingTree
