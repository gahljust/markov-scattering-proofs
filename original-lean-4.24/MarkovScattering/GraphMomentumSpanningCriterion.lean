import MarkovScattering.GraphMomentumSpanningReadout

/-!
Complete controllability of balanced momentum injections detects graph
connectivity, provided the momentum group can carry a nonzero value.
-/

namespace MarkovScattering.GraphMomentum

open EdgeJobs

variable {V E K : Type*} [DecidableEq V] [Fintype E] [AddCommGroup K]

/-- A partial sum of the incidence contribution counts just the two
endpoints' individual memberships. -/
theorem cut_incidence (S : Finset V) (s t : V) (q : K) :
    (∑ v ∈ S, incidence s t q v) =
      (if t ∈ S then q else 0) - (if s ∈ S then q else 0) := by
  simp [incidence, Finset.sum_sub_distrib]

/-- Any vertex set untouched by crossing edges has zero net divergence. -/
theorem isolated_cut_has_zero_divergence (S : Finset V) (s t : E → V) (q : E → K)
    (closed : ∀ e, s e ∈ S ↔ t e ∈ S) :
    ∑ v ∈ S, incidenceDivergence s t q v = 0 := by
  simp only [incidenceDivergence, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [cut_incidence, closed, sub_self, Finset.sum_const_zero]

variable {m : ℕ} {G : Network m E}

/-- If all balanced injections can be routed in one nontrivial momentum
group, each pair of vertices must be connected. -/
theorem preconnected_of_routes_all [Nontrivial K]
    (routeAll : ∀ x : Fin m → K, (∑ v, x v = 0) →
      ∃ q : E → K, incidenceDivergence G.source G.target q = x) :
    G.graph.Preconnected := by
  classical
  intro u v
  by_contra h
  let S : Finset (Fin m) := Finset.univ.filter (fun a => G.graph.Reachable u a)
  have hu : u ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hv : v ∉ S := fun hv => h (Finset.mem_filter.1 hv).2
  have closed (e : E) : G.source e ∈ S ↔ G.target e ∈ S := by
    by_cases hs : G.source e = G.target e
    · rw [hs]
    · have hadj : G.graph.Adj (G.source e) (G.target e) := ⟨hs, e, Or.inl ⟨rfl, rfl⟩⟩
      constructor
      · intro he
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 he).2.trans hadj.reachable⟩
      · intro he
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 he).2.trans hadj.symm.reachable⟩
  obtain ⟨p, hp⟩ := exists_ne (0 : K)
  obtain ⟨q, hq⟩ := routeAll (incidence v u p) (incidence_conserves v u p)
  have balance := isolated_cut_has_zero_divergence S G.source G.target q closed
  rw [hq, cut_incidence, if_pos hu, if_neg hv, sub_zero] at balance
  exact hp balance

/-- On a nonempty finite network, surjectivity onto the balanced subgroup
over a nontrivial abelian momentum group is equivalent to connectivity. -/
theorem network_preconnected_iff_routes_all [DecidableEq E] [Nontrivial K] (nonempty : 0 < m) :
    G.graph.Preconnected ↔ ∀ x : Fin m → K, (∑ v, x v = 0) →
      ∃ q : E → K, incidenceDivergence G.source G.target q = x := by
  exact ⟨fun h x hx => (network_divergence_image nonempty h x).2 hx,
    preconnected_of_routes_all⟩

end MarkovScattering.GraphMomentum
