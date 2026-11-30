import MarkovScattering.EdgeCuts
import MarkovScattering.GraphMomentumRouting
import Mathlib.Logic.Equiv.Set

/-!
A finite preconnected labelled network has a routing certificate. The
construction grows from one vertex and uses an actual edge on each
boundary, so parallel edges and loops are handled without identifications.
-/

namespace MarkovScattering.GraphMomentum

open EdgeJobs

variable {m n : ℕ} {E : Type*}

/-- A rooted routing tree embedded in the original network. Each abstract
tree edge uses its own original label, in either orientation. -/
structure EmbeddedTree (G : Network m E) (n : ℕ) where
  tree : RoutingTree n
  vertex : Fin (n+1) ↪ Fin m
  edge : Fin n ↪ E
  endpoints : ∀ i,
    (G.source (edge i) = vertex (tree.source i) ∧
      G.target (edge i) = vertex (tree.target i)) ∨
    (G.target (edge i) = vertex (tree.source i) ∧
      G.source (edge i) = vertex (tree.target i))

private def prependEmbedding {U : Type*} {n : ℕ} (e : Fin n ↪ U) (a : U)
    (fresh : ∀ i, e i ≠ a) : Fin (n+1) ↪ U where
  toFun := Fin.cons a e
  inj' := by
    intro i j eq
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (fresh j eq.symm).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (fresh i eq).elim
      | succ j => exact congrArg Fin.succ (e.injective eq)

private theorem source_mem_vertices (G : Network m E) (T : EmbeddedTree G n) (i : Fin n) :
    G.source (T.edge i) ∈ Finset.univ.image T.vertex := by
  rcases T.endpoints i with ⟨h,_⟩ | ⟨_,h⟩
  · exact Finset.mem_image.2 ⟨T.tree.source i, Finset.mem_univ _, h.symm⟩
  · exact Finset.mem_image.2 ⟨T.tree.target i, Finset.mem_univ _, h.symm⟩

private theorem target_mem_vertices (G : Network m E) (T : EmbeddedTree G n) (i : Fin n) :
    G.target (T.edge i) ∈ Finset.univ.image T.vertex := by
  rcases T.endpoints i with ⟨_,h⟩ | ⟨h,_⟩
  · exact Finset.mem_image.2 ⟨T.tree.target i, Finset.mem_univ _, h.symm⟩
  · exact Finset.mem_image.2 ⟨T.tree.source i, Finset.mem_univ _, h.symm⟩

/-- The endpoint certificate can be extended by any edge crossing its
vertex set, using the old endpoint as the parent of the new leaf. -/
private theorem extend_tree (G : Network m E) (T : EmbeddedTree G n)
    (hG : G.graph.Preconnected) (room : n+1 < m) : Nonempty (EmbeddedTree G (n+1)) := by
  let vertices := Finset.univ.image T.vertex
  have ne : vertices ≠ Finset.univ := by
    intro h
    have card : vertices.card = n+1 := by
      simp [vertices, Finset.card_image_of_injective _ T.vertex.injective]
    rw [h, Finset.card_univ, Fintype.card_fin] at card
    omega
  obtain ⟨outside, hout⟩ := not_forall.mp (fun h => ne (Finset.eq_univ_of_forall h))
  have hin : T.vertex 0 ∈ vertices := Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
  obtain ⟨p⟩ := hG (T.vertex 0) outside
  obtain ⟨d, _, hdIn, hdOut⟩ := p.exists_boundary_dart (vertices : Set (Fin m)) hin hout
  obtain ⟨parent, _, hp⟩ := Finset.mem_image.1 hdIn
  obtain ⟨a, ha⟩ := d.adj.2
  have newVertex (i : Fin (n+1)) : T.vertex i ≠ d.snd :=
    fun h => hdOut (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)
  have newEdge (i : Fin n) : T.edge i ≠ a := by
    intro eq
    rcases ha with ⟨_,h⟩ | ⟨_,h⟩
    · apply hdOut
      rw [← h, ← eq]
      exact target_mem_vertices G T i
    · apply hdOut
      rw [← h, ← eq]
      exact source_mem_vertices G T i
  refine ⟨⟨T.tree.attach parent, prependEmbedding T.vertex d.snd newVertex,
    prependEmbedding T.edge a newEdge, ?_⟩⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change (G.source a = T.vertex parent ∧ G.target a = d.snd) ∨
      (G.target a = T.vertex parent ∧ G.source a = d.snd)
    rw [hp]
    exact ha
  | succ i => exact T.endpoints i

/-- For every feasible size, a preconnected network has an embedded
rooted routing tree of that size. -/
theorem exists_embedded_tree (G : Network m E) (hG : G.graph.Preconnected) (size : n+1 ≤ m) :
    Nonempty (EmbeddedTree G n) := by
  induction n with
  | zero =>
    let root : Fin m := ⟨0, by omega⟩
    exact ⟨⟨.root, ⟨fun _ => root, fun a b _ => Fin.ext (by omega)⟩,
      ⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨T⟩ := ih (by omega)
    exact extend_tree G T hG (by omega)

noncomputable def spanningTree (G : Network (n+1) E) (hG : G.graph.Preconnected) :
    EmbeddedTree G n :=
  Classical.choice (exists_embedded_tree G hG le_rfl)

namespace EmbeddedTree

variable {G : Network (n+1) E} (T : EmbeddedTree G n)

noncomputable def vertexEquiv : Fin (n+1) ≃ Fin (n+1) :=
  Equiv.ofBijective T.vertex ⟨T.vertex.injective, Finite.injective_iff_surjective.mp T.vertex.injective⟩

end EmbeddedTree

end MarkovScattering.GraphMomentum
