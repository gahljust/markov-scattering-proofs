import MarkovScattering.GraphMomentumSpanningFiber
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
A choice of embedded routing tree splits the full flow group into
balanced vertex injections and one independent group copy per unused
edge. The splitting is compatible with homomorphisms of momentum groups.
-/

namespace MarkovScattering.GraphMomentum

open EdgeJobs

variable {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [AddCommGroup K]

def balancedInjections (V K : Type*) [Fintype V] [AddCommGroup K] :
    AddSubgroup (V → K) where
  carrier := {x | ∑ v, x v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (∑ v, a v) = 0 at ha
    change (∑ v, b v) = 0 at hb
    change (∑ v, (a v + b v)) = 0
    simp [Finset.sum_add_distrib, ha, hb]
  neg_mem' := by
    intro a ha
    change (∑ v, a v) = 0 at ha
    change (∑ v, -a v) = 0
    simp [Finset.sum_neg_distrib, ha]

omit [Fintype V] in
theorem incidence_add (s t : V) (q q' : K) :
    incidence s t (q + q') = incidence s t q + incidence s t q' := by
  funext v
  by_cases hs : s = v <;> by_cases ht : t = v <;> simp [incidence, hs, ht]
  abel

omit [Fintype V] in
theorem incidenceDivergence_add (s t : E → V) (q q' : E → K) :
    incidenceDivergence s t (q + q') =
      incidenceDivergence s t q + incidenceDivergence s t q' := by
  simp only [incidenceDivergence, Pi.add_apply, incidence_add, Finset.sum_add_distrib]

omit [Fintype V] in
theorem incidenceDivergence_map {J : Type*} [AddCommGroup J] (h : K →+ J)
    (s t : E → V) (q : E → K) :
    incidenceDivergence s t (h ∘ q) = h ∘ incidenceDivergence s t q := by
  funext v
  simp only [incidenceDivergence, Function.comp_apply, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : s e = v <;> by_cases ht : t e = v <;> simp [incidence, hs, ht]

/-- The oriented incidence homomorphism lands in the balanced subgroup. -/
def balancedDivergenceHom (s t : E → V) : (E → K) →+ balancedInjections V K where
  toFun q := ⟨incidenceDivergence s t q, incidenceDivergence_balanced s t q⟩
  map_zero' := by
    apply Subtype.ext
    ext v
    simp [incidenceDivergence, incidence, Finset.sum_apply]
  map_add' q q' := Subtype.ext (incidenceDivergence_add s t q q')

namespace EmbeddedTree

variable {n : ℕ} {G : Network (n+1) E} [DecidableEq E] (T : EmbeddedTree G n)

theorem restore_chord (x : Fin (n+1) → K) (r : T.Chord → K) (c : T.Chord) :
    T.restoreFlow x r c.1 = r c := by
  exact congrArg (fun qr : (Fin n → K) × (T.Chord → K) => qr.2 c)
    (T.flowCoordinates.apply_symm_apply
      (T.tree.route (T.pullBalance x - RoutingTree.chordBalance T.chordSource T.chordTarget r), r))

/-- A natural additive coordinate description of all edge flows, given a
chosen spanning certificate. The first coordinate is ordinary divergence. -/
noncomputable def splitting : (E → K) ≃+ (balancedInjections (Fin (n+1)) K × (T.Chord → K)) where
  toFun q := (balancedDivergenceHom G.source G.target q, fun c => q c.1)
  invFun xr := T.restoreFlow xr.1.1 xr.2
  left_inv q := T.restore_coordinates q _ rfl
  right_inv xr := Prod.ext (Subtype.ext (T.restore_divergence xr.1.1 xr.1.2 xr.2))
    (funext fun c => T.restore_chord xr.1.1 xr.2 c)
  map_add' q q' := Prod.ext ((balancedDivergenceHom G.source G.target).map_add q q') rfl

theorem splitting_natural {J : Type*} [AddCommGroup J] (h : K →+ J) (q : E → K) :
    ((T.splitting (K := J) (h ∘ q)).1.1 = h ∘ (T.splitting (K := K) q).1.1) ∧
      (T.splitting (K := J) (h ∘ q)).2 = h ∘ (T.splitting (K := K) q).2 :=
  ⟨incidenceDivergence_map h G.source G.target q, rfl⟩

/-- Routing commutes with every additive change of momentum coefficients. -/
theorem restore_natural {J : Type*} [AddCommGroup J] (h : K →+ J)
    (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) (r : T.Chord → K) :
    T.restoreFlow (h ∘ x) (h ∘ r) = h ∘ T.restoreFlow x r := by
  let q := h ∘ T.restoreFlow x r
  have hd : incidenceDivergence G.source G.target q = h ∘ x := by
    unfold q
    rw [incidenceDivergence_map, T.restore_divergence x hx r]
  have hc : (T.flowCoordinates q).2 = h ∘ r := by
    funext c
    rw [flowCoordinates_chords]
    change h (T.restoreFlow x r c.1) = h (r c)
    rw [T.restore_chord]
  rw [← hc]
  exact T.restore_coordinates q _ hd

end EmbeddedTree

end MarkovScattering.GraphMomentum
