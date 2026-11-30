import MarkovScattering.PlanarTrace
import MarkovScattering.DeletionEvaluator

/-! Edge jobs on an arbitrary finite labelled multigraph. The real, zero-injection
case gives a positive stochastic trace. Distinct edges may have the same endpoints.
An edge with identical endpoints makes zero contribution to every cut. -/

namespace MarkovScattering.EdgeJobs

noncomputable section
variable {m : ℕ} {E : Type*} [Fintype E]

structure Network (m : ℕ) (E : Type*) where
  source : E → Fin m
  target : E → Fin m
  energy : E → ℝ

namespace Network
variable (G : Network m E)

def graph : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ ∃ e, (G.source e = a ∧ G.target e = b) ∨ (G.target e = a ∧ G.source e = b)
  symm a b h := ⟨h.1.symm, by obtain ⟨e,h⟩ := h.2; exact ⟨e, h.elim (fun x => Or.inr x.symm) (fun x => Or.inl x.symm)⟩⟩
  loopless _ h := h.1 rfl

def crossing (S : Finset (Fin m)) (e : E) : ℝ :=
  if G.source e ∈ S ↔ G.target e ∈ S then 0 else G.energy e

def cut (S : Finset (Fin m)) : ℝ := ∑ e, G.crossing S e

def scale : ℝ := 2 * ∑ e, G.energy e

/-- Total vertex allocation counts an internal edge at both of its endpoints. -/
def allocated (S : Finset (Fin m)) : ℝ :=
  ∑ e, ((if G.source e ∈ S then G.energy e else 0) + (if G.target e ∈ S then G.energy e else 0))

def internal (S : Finset (Fin m)) : ℝ :=
  ∑ e, if G.source e ∈ S ∧ G.target e ∈ S then 2 * G.energy e else 0

theorem allocated_sub_internal (S : Finset (Fin m)) : G.allocated S - G.internal S = G.cut S := by
  rw [allocated, internal, ← Finset.sum_sub_distrib, cut]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : G.source e ∈ S <;> by_cases ht : G.target e ∈ S <;>
    simp [crossing, hs, ht]
  ring

@[simp] theorem cut_univ : G.cut Finset.univ = 0 := by simp [cut, crossing]

theorem cut_compl (S : Finset (Fin m)) : G.cut Sᶜ = G.cut S := by
  simp [cut, crossing, not_iff_not]

theorem cut_additive : AdditiveOn G.graph G.cut Finset.univ := by
  intro A B _ h
  rw [cut, cut, cut, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have leftRight : G.source e ∈ A → G.target e ∈ B → False := by
    intro ha hb
    have hn : G.source e ≠ G.target e := fun eq => (Finset.disjoint_left.mp h.1 ha) (eq ▸ hb)
    exact h.2 _ ha _ hb ⟨hn, e, Or.inl ⟨rfl,rfl⟩⟩
  have rightLeft : G.target e ∈ A → G.source e ∈ B → False := by
    intro ha hb
    have hn : G.target e ≠ G.source e := fun eq => (Finset.disjoint_left.mp h.1 ha) (eq ▸ hb)
    exact h.2 _ ha _ hb ⟨hn, e, Or.inr ⟨rfl,rfl⟩⟩
  have ds : G.source e ∈ A → G.source e ∉ B := fun ha => Finset.disjoint_left.mp h.1 ha
  have dt : G.target e ∈ A → G.target e ∉ B := fun ha => Finset.disjoint_left.mp h.1 ha
  by_cases a : G.source e ∈ A <;> by_cases b : G.target e ∈ A <;>
    by_cases c : G.source e ∈ B <;> by_cases d : G.target e ∈ B <;>
    simp_all [crossing]

theorem cut_pos (hG : G.graph.Preconnected) (hω : ∀ e, 0 < G.energy e)
    (S : Finset (Fin m)) (hs : S.Nonempty) (hp : S ≠ Finset.univ) : 0 < G.cut S := by
  obtain ⟨u,hu⟩ := hs
  have hv' : ¬∀ v, v ∈ S := fun h => hp (Finset.eq_univ_of_forall h)
  obtain ⟨v,hv⟩ := not_forall.mp hv'
  obtain ⟨p⟩ := hG u v
  obtain ⟨d,_,h₁,h₂⟩ := p.exists_boundary_dart (S : Set (Fin m)) hu hv
  obtain ⟨e,he⟩ := d.adj.2
  apply Finset.sum_pos' (fun i _ => by unfold crossing; split; exact le_rfl; exact (hω i).le)
  refine ⟨e, Finset.mem_univ _, ?_⟩
  have hne : ¬(G.source e ∈ S ↔ G.target e ∈ S) := by
    rcases he with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]; exact fun h => h₂ (h.mp h₁)
    · rw [a,b]; exact fun h => h₂ (h.mpr h₁)
  simpa [crossing, hne] using hω e

theorem cut_le_sum (hω : ∀ e, 0 ≤ G.energy e) (S : Finset (Fin m)) :
    G.cut S ≤ ∑ e, G.energy e := by
  apply Finset.sum_le_sum
  intro e _
  unfold crossing
  split <;> simp [hω]

theorem positiveSlacks (hm : 2 ≤ m) (hG : G.graph.Preconnected) (hω : ∀ e, 0 < G.energy e) :
    WordChain.PositiveSlacks G.cut G.scale := by
  let a : Fin m := ⟨0, by omega⟩
  have hp := G.cut_pos hG hω {a} (Finset.singleton_nonempty a) (WordGeometry.singleton_proper hm a)
  have h := G.cut_le_sum (fun e => (hω e).le) {a}
  exact ⟨by unfold scale; linarith, G.cut_pos hG hω⟩

theorem upper (hω : ∀ e, 0 ≤ G.energy e) (S : Finset (Fin m)) : G.cut S ≤ G.scale := by
  have h := G.cut_le_sum hω S
  have h0 := Finset.sum_nonneg (s := Finset.univ) (fun e _ => hω e)
  unfold scale
  linarith

/-- The measured return on a connected positive-energy network equals the
sum of time-order denominators. Graphs with cycles and parallel lines are included. -/
theorem graph_trace_return (hm : 2 ≤ m) (hG : G.graph.Preconnected) (hω : ∀ e, 0 < G.energy e) :
    wordTraceReturn (by omega) G.cut G.scale (G.positiveSlacks hm hG hω)
      (fun S _ _ => G.upper (fun e => (hω e).le) S) =
      1 + G.scale ^ (m-1) * rootOrderSum G.cut Finset.univ :=
  wordTraceReturn_eq hm _ _ _ _

end Network
end
end MarkovScattering.EdgeJobs
