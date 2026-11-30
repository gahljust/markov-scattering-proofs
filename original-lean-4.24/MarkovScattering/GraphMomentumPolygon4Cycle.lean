import MarkovScattering.GraphMomentumPolygon4Readout

/-! A cycle graph implements the polygon experiment by conservation at every
vertex. The common loop variable appears after eliminating the tree momenta. -/

namespace MarkovScattering.GraphMomentum.Polygon
noncomputable section
open RoutingTree Lattice Filter Topology

/-- The directed chain from the last vertex to vertex zero. -/
def cycleTree : (n : ℕ) → RoutingTree n
  | 0 => .root
  | n+1 => .attach (cycleTree n) 0

/-- Close the chain with a single directed edge from zero to the last vertex. -/
def cycleSource (n : ℕ) : Unit → Fin (n+1) := fun _ => 0

def cycleTarget (n : ℕ) : Unit → Fin (n+1) := fun _ => Fin.last n

private theorem chain_divergence {K : Type*} [AddCommGroup K] (n : ℕ) (r : K) :
    (cycleTree n).divergence (fun _ => r) = incidence (Fin.last n) 0 r := by
  induction n with
  | zero =>
    funext v
    change 0 = incidence (0 : Fin 1) 0 r v
    simp [incidence]
  | succ n ih =>
    funext v
    cases v using Fin.cases with
    | zero =>
      have hlast : Fin.last (n+1) ≠ (0 : Fin (n+1+1)) := by
        intro h
        have hh := congrArg Fin.val h
        simp at hh
      simp [cycleTree, divergence, incidence, hlast]
    | succ v =>
      have hlast : (Fin.last n).succ = Fin.last (n+1) := rfl
      have hh : (Fin.last (n+1) = v.succ) ↔ Fin.last n = v := by
        rw [← hlast, Fin.succ_inj]
      change ((cycleTree n).divergence (fun _ => r) v) - (if v=0 then r else 0) = _
      rw [ih]
      simp only [incidence, Ne.symm (Fin.succ_ne_zero v), if_false, hh]
      by_cases hv : v = 0
      · simp [hv]
      · simp [hv, Ne.symm hv]

/-- After conservation eliminates the tree, all internal momenta are equal. -/
theorem cycle_route {K : Type*} [AddCommGroup K] (n : ℕ) (r : Unit → K) :
    (cycleTree n).route (0-chordBalance (cycleSource n) (cycleTarget n) r) = fun _ => r () := by
  rw [← (cycleTree n).route_divergence (fun _ => r ())]
  congr 1
  rw [chain_divergence]
  funext v
  simp [chordBalance, cycleSource, cycleTarget, incidence, zero_sub, neg_sub]

/-- For fixed edge offsets, the prescribed physical injection is their oriented
vertex balance. Translating every edge by the same loop momentum leaves it fixed. -/
def cycleInjection {K : Type*} [AddCommGroup K] {N : ℕ} (q : Fin (N+1) → K) :
    Fin (N+1) → K :=
  (cycleTree N).divergence (fun i => q i.succ) +
    chordBalance (cycleSource N) (cycleTarget N) (fun _ => q 0)

theorem cycleInjection_conserved {K : Type*} [AddCommGroup K] {N : ℕ}
    (q : Fin (N+1) → K) : ∑ v, cycleInjection q v = 0 := by
  simp only [cycleInjection, Pi.add_apply, Finset.sum_add_distrib, divergence_conserves,
    chordBalance_conserves, add_zero]

theorem cycleInjection_add_loop {K : Type*} [AddCommGroup K] {N : ℕ}
    (q : Fin (N+1) → K) (k : K) : cycleInjection (fun i => k + q i) = cycleInjection q := by
  have hi (s t : Fin (N+1)) (a b : K) :
      incidence s t (a+b) = incidence s t a + incidence s t b := by
    funext v
    by_cases ht : t=v <;> by_cases hs : s=v <;> simp [incidence, ht, hs, add_comm]
  have hc : cycleInjection (fun _ : Fin (N+1) => k) = 0 := by
    rw [cycleInjection, chain_divergence]
    funext v
    simp [chordBalance, cycleSource, cycleTarget, incidence]
  have he : cycleInjection (fun i => k + q i) =
      cycleInjection (fun _ : Fin (N+1) => k) + cycleInjection q := by
    simp only [cycleInjection, divergence_eq_incidence, chordBalance, hi, Finset.sum_add_distrib]
    abel
  rwa [hc, zero_add] at he

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A genuinely momentum-conserving cycle readout. Every line uses the offset
appropriate to that edge and each vertex tests equality of incoming and outgoing
grid momenta. Physical injections are the differences of neighbouring offsets. -/
def cycleCalibrated {N : ℕ} (n : ℕ) {a : ℝ} (ha : 0 < a) {m : Fin (N+1) → ℝ}
    (hm : ∀ i, 0 < m i) (q : Fin (N+1) → D → ℝ) : ℂ :=
  let K := D → ZMod (n+1)
  let w : Fin (N+1) → K → ℂ := fun i k =>
    measuredLine (hm i) ha ((fun j => ZMod.toAddCircle (k j)) + angle a (q i))
  (((a⁻¹ ^ Fintype.card D : ℝ) : ℂ)) *
    ((cycleTree N).graphReadout (cycleSource N) (cycleTarget N)
        (fun i => w i.succ) (fun _ => w 0) (0 : Fin (N+1) → K) / (Fintype.card K : ℂ))

/-- The independently sampled product is exactly the cycle graph readout
at every grid resolution and spacing. -/
theorem cycleCalibrated_eq {N : ℕ} (n : ℕ) {a : ℝ} (ha : 0 < a) {m : Fin (N+1) → ℝ}
    (hm : ∀ i, 0 < m i) (q : Fin (N+1) → D → ℝ) :
    cycleCalibrated n ha hm q = calibrated n ha hm q := by
  unfold cycleCalibrated calibrated Grid.average
  dsimp only
  rw [(cycleTree N).graphReadout_eq_loops _ _ _ _ _ (by simp)]
  simp only [cycle_route, Fintype.prod_unique, torusWeights, ContinuousMap.coe_mk, Fin.prod_univ_succ]
  congr 2
  let e := Equiv.funUnique Unit (D → ZMod (n+1))
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- The full four-dimensional limit for finite momentum-conserving cycles with
at least three lines. -/
theorem cycle_to_polygon4 {N : ℕ} {m : Fin (N+1) → ℝ} (hm : ∀ i, 0 < m i)
    (q : Fin (N+1) → Fin 4 → ℝ) (h : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a, ∀ᶠ n in atTop,
      dist (cycleCalibrated n ha hm q) (physicalIntegral m q : ℂ) < ε := by
  simp_rw [cycleCalibrated_eq]
  exact finite_markov_to_polygon4 hm q (by rw [Fintype.card_fin]; omega) hε

end
end MarkovScattering.GraphMomentum.Polygon
