import MarkovScattering.GraphMomentumFlatLoops

/-! Finite momentum-conserving Markov experiments with the massive line
read from the killed walk. External real energies can be prescribed exactly
even when they are between finite grid labels. -/

namespace MarkovScattering.GraphMomentum.FlatLoops
noncomputable section
open Filter Topology RoutingTree Lattice
variable {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- Physical frequency converted to its phase on the lattice. -/
def phaseMap (a : ℝ) : ℝ →+ UnitAddCircle where
  toFun k := ((a/(2*Real.pi)*k : ℝ) : UnitAddCircle)
  map_zero' := by simp
  map_add' k l := by simp [mul_add]

/-- The scalar line on the circle includes the physical a² normalization. -/
def walkLine {m a : ℝ} (hm : 0 < m) (ha : 0 < a) : C(UnitAddCircle,ℂ) where
  toFun p := ((a^2 : ℝ) : ℂ) * Lattice.propagator ((a*m)^2) (sq_pos_of_pos (mul_pos ha hm)) (fun _ : Fin 1 => p)
  continuous_toFun := continuous_const.mul ((Lattice.propagator _ _).continuous.comp
    (continuous_pi fun _ => continuous_id))

theorem walkLine_from_signal {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (p : UnitAddCircle) :
    walkLine hm ha p = (a^2 : ℝ) * ((∑' j, signal ((a*m)^2) (fun _ : Fin 1 => p) j (some (0,true))) /
      (scale (Fin 1) ((a*m)^2) : ℂ)) := by
  rw [measured_propagator (sq_pos_of_pos (mul_pos ha hm))]
  rfl

theorem walkLine_phase {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (k : ℝ) :
    walkLine hm ha (phaseMap a k) = (line m a k : ℂ) := by
  have h : (fun _ : Fin 1 => phaseMap a k) = angle a (fun _ : Fin 1 => k) := by
    funext j
    change ((a/(2*Real.pi)*k : ℝ) : UnitAddCircle) = ((a*k/(2*Real.pi) : ℝ) : UnitAddCircle)
    congr 1
    ring
  exact (congrArg (fun p => ((a^2 : ℝ) : ℂ) * Lattice.propagator ((a*m)^2) (sq_pos_of_pos (mul_pos ha hm)) p) h).trans
    (rescaled_propagator hm ha _)

def routed (T : RoutingTree n) (s t : C → Fin (n+1)) (x : Fin (n+1) → ℝ) (i : Fin n) (r : C → ℝ) :=
  T.route (x-chordBalance s t r) i

omit [DecidableEq C] in
theorem routed_continuous (T : RoutingTree n) (s t : C → Fin (n+1)) (x : Fin (n+1) → ℝ) (i : Fin n) :
    Continuous (routed T s t x i) :=
  (T.route_continuous i).comp (continuous_const.sub (chord_continuous s t))

def torusWeight {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) : C(UnitAddTorus C,ℂ) where
  toFun r := (∏ i, walkLine (ht i) ha (T.route ((fun v => phaseMap a (x.1 v))-chordBalance s t r) i)) *
    ∏ j, walkLine (hc j) ha (r j)
  continuous_toFun := by
    apply Continuous.mul
    · apply continuous_finset_prod
      intro i _
      exact (walkLine (ht i) ha).continuous.comp
        ((T.route_continuous i).comp (continuous_const.sub (chord_continuous s t)))
    · exact continuous_finset_prod _ (fun j _ => (walkLine (hc j) ha).continuous.comp (continuous_apply j))

omit [DecidableEq C] in
theorem torusWeight_phase {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) (r : C → ℝ) :
    torusWeight ha T s t ht hc x (fun j => phaseMap a (r j)) =
      (weights mt mc (routed T s t x.1) a r : ℂ) := by
  have h : (fun v => phaseMap a (x.1 v)) - chordBalance s t (fun j => phaseMap a (r j)) =
      fun v => phaseMap a ((x.1-chordBalance s t r) v) := by
    rw [chordBalance_map]
    ext v
    simp
  simp only [torusWeight,ContinuousMap.coe_mk,h,route_map,walkLine_phase,weights,routed,Complex.ofReal_mul,Complex.ofReal_prod]

/-- A row-stochastic graph measurement on a finite cyclic momentum grid;
the line functions come from the independent nearest-neighbour path experiment. -/
def finiteGraph (k : ℕ) {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) : ℂ :=
  T.graphReadout s t (fun i q => walkLine (ht i) ha (phaseMap a (T.route x.1 i)+ZMod.toAddCircle q))
    (fun j q => walkLine (hc j) ha (ZMod.toAddCircle q)) (0 : Fin (n+1) → ZMod (k+1)) /
    (Fintype.card (C → ZMod (k+1)) : ℂ)

theorem finiteGraph_eq_average (k : ℕ) {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) :
    finiteGraph k ha T s t ht hc x = Grid.average k (torusWeight ha T s t ht hc x) := by
  unfold finiteGraph Grid.average
  rw [T.graphReadout_eq_loops _ _ _ _ _ (by simp)]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  let f : ZMod (k+1) →+ UnitAddCircle := ZMod.toAddCircle
  have he : (fun v => phaseMap a (x.1 v))-chordBalance s t (fun j => f (r j)) =
      (fun v => phaseMap a (x.1 v)) + (fun v => f ((-chordBalance s t r) v)) := by
    rw [chordBalance_map]
    ext v
    simp [sub_eq_add_neg]
  change _ = (∏ i, walkLine (ht i) ha (T.route ((fun v => phaseMap a (x.1 v))-chordBalance s t (fun j => f (r j))) i)) * _
  rw [he,route_add,route_map,route_map,zero_sub]
  rfl

theorem finiteGraph_tendsto {a : ℝ} (ha : 0 < a) (T : RoutingTree n) (s t : C → Fin (n+1))
    {mt : Fin n → ℝ} {mc : C → ℝ} (ht : ∀ i, 0 < mt i) (hc : ∀ j, 0 < mc j)
    (x : {z : Fin (n+1) → ℝ // ∑ i, z i = 0}) :
    Tendsto (fun k => finiteGraph k ha T s t ht hc x) atTop (𝓝 (Grid.haar (torusWeight ha T s t ht hc x))) := by
  simp_rw [finiteGraph_eq_average]
  exact Grid.average_tendsto _

end
end MarkovScattering.GraphMomentum.FlatLoops
