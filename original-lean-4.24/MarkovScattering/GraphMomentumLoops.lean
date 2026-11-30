import MarkovScattering.GraphMomentumRouting

/-! On a graph presented by a spanning tree and any list of additional edges,
the calibrated Markov experiment equals a sum over just the independent loops. -/

namespace MarkovScattering.GraphMomentum.RoutingTree
noncomputable section
variable {n : ℕ} {C K : Type*} [Fintype C] [DecidableEq C] [AddCommGroup K]

def chordBalance (s t : C → Fin (n+1)) (r : C → K) : Fin (n+1) → K :=
  ∑ i, incidence (s i) (t i) (r i)

omit [DecidableEq C] in
theorem chordBalance_conserves (s t : C → Fin (n+1)) (r : C → K) :
    ∑ v, chordBalance s t r v = 0 := by
  simp only [chordBalance,Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [incidence_conserves]

/-- The finite experiment processes both the tree edges and chords by the same
local transfer. Its observation retains the final vertex momentum balances. -/
def graphReadout [Fintype K] [DecidableEq K] (T : RoutingTree n) (s t : C → Fin (n+1))
    (wt : Fin n → K → ℂ) (wc : C → K → ℂ) (x : Fin (n+1) → K) : ℂ :=
  labelledReadout (Sum.elim (fun i => incidence (T.source i) (T.target i)) (fun i => incidence (s i) (t i)))
    (Sum.elim wt wc) x

/-- The sum has one freely chosen momentum per chord. The momenta in the tree
are fixed by conservation once the chord momenta and external injections are given. -/
theorem graphReadout_eq_loops [Fintype K] [DecidableEq K] (T : RoutingTree n) (s t : C → Fin (n+1))
    (wt : Fin n → K → ℂ) (wc : C → K → ℂ) (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) :
    T.graphReadout s t wt wc x =
      ∑ r : C → K, (∏ i, wt i (T.route (x-chordBalance s t r) i)) * ∏ j, wc j (r j) := by
  rw [graphReadout,labelledReadout_eq,flowSum,
    ← (Equiv.sumArrowEquivProdArrow (Fin n) C K).symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Eq.trans _ (T.eliminate (chordBalance s t)
    (fun q r => (∏ i, wt i (q i)) * ∏ j, wc j (r j)) x hx (chordBalance_conserves s t))
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_sum_type,Fintype.prod_sum_type,T.divergence_eq_incidence]
  rfl

theorem route_map {J : Type*} [AddCommGroup J] (f : K →+ J) (T : RoutingTree n) (x : Fin (n+1) → K) :
    T.route (fun i => f (x i)) = fun i => f (T.route x i) := by
  induction T with
  | root => exact Subsingleton.elim _ _
  | attach T p ih =>
    ext i
    cases i using Fin.cases with
    | zero => simp [route]
    | succ i =>
      simp only [route,Fin.cons_succ]
      have h := congrFun (ih (fun v => x v.succ + if v=p then x 0 else 0)) i
      simpa [apply_ite] using h

theorem route_add (T : RoutingTree n) (x y : Fin (n+1) → K) :
    T.route (x+y) = T.route x + T.route y := by
  induction T with
  | root => exact Subsingleton.elim _ _
  | attach T p ih =>
    ext i
    cases i using Fin.cases with
    | zero => simp [route]
    | succ i =>
      simp only [route,Fin.cons_succ,Pi.add_apply]
      have h : (fun v => (x v.succ + y v.succ) + if v=p then x 0+y 0 else 0) =
          (fun v => x v.succ + if v=p then x 0 else 0) + (fun v => y v.succ + if v=p then y 0 else 0) := by
        funext v
        by_cases hv : v=p <;> simp [hv]
        abel
      rw [h,ih]
      rfl

omit [DecidableEq C] in
theorem chordBalance_map {J : Type*} [AddCommGroup J] (f : K →+ J) (s t : C → Fin (n+1)) (r : C → K) :
    chordBalance s t (fun i => f (r i)) = fun v => f (chordBalance s t r v) := by
  ext v
  simp only [chordBalance,Finset.sum_apply,map_sum,incidence,map_sub]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : s i=v <;> by_cases ht : t i=v <;> simp [hs,ht]

end
end MarkovScattering.GraphMomentum.RoutingTree
