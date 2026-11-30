import MarkovScattering.ParticleDiracLineResponse
import Mathlib.Topology.Instances.Matrix

/-! At fixed finite photon order the square-free coefficient is a finite
polynomial in the local source and free inverses. Thus the rank expansion
passes to the continuum as soon as these gates converge. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix Filter Topology
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {X : Type*} {l : Filter X}

omit [Fintype J] in
private theorem blockDiagonal_tendsto {G : X → Finset J → SpinMatrix} {g : Finset J → SpinMatrix}
    (hG : ∀ S, Tendsto (fun x => G x S) l (𝓝 (g S))) :
    Tendsto (fun x => Matrix.blockDiagonal (G x)) l (𝓝 (Matrix.blockDiagonal g)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro b
  rcases a with ⟨i,S⟩
  rcases b with ⟨j,T⟩
  by_cases h : S=T
  · subst T
    simpa only [Matrix.blockDiagonal_apply_eq] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hG S) i) j)
  · simpa only [Matrix.blockDiagonal_apply_ne _ _ _ h] using
      (tendsto_const_nhds : Tendsto (fun _ : X => (0:ℂ)) l (𝓝 0))

omit [Fintype J] in
private theorem strictSource_tendsto {W : X → Finset J → Finset J → SpinMatrix}
    {w : Finset J → Finset J → SpinMatrix}
    (hW : ∀ T S, Tendsto (fun x => W x T S) l (𝓝 (w T S))) :
    Tendsto (fun x => strictSource (W x)) l (𝓝 (strictSource w)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro b
  rcases a with ⟨i,T⟩
  rcases b with ⟨j,S⟩
  by_cases h : S ⊂ T
  · simpa only [strictSource,h,if_true] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hW T S) i) j)
  · simpa only [strictSource,h,if_false] using
      (tendsto_const_nhds : Tendsto (fun _ : X => (0:ℂ)) l (𝓝 0))

theorem finiteResponse_tendsto {G : X → Finset J → SpinMatrix} {g : Finset J → SpinMatrix}
    {W : X → Finset J → Finset J → SpinMatrix} {w : Finset J → Finset J → SpinMatrix}
    (hG : ∀ S, Tendsto (fun x => G x S) l (𝓝 (g S)))
    (hW : ∀ T S, Tendsto (fun x => W x T S) l (𝓝 (w T S))) :
    Tendsto (fun x => finiteResponse (G x) (W x)) l (𝓝 (finiteResponse g w)) := by
  have hB := blockDiagonal_tendsto hG
  have hT := strictSource_tendsto hW
  have hN : Tendsto (fun x => weightedSource (G x) (W x)) l (𝓝 (weightedSource g w)) :=
    hB.mul hT
  exact (tendsto_finset_sum _ (fun k _ => hN.pow k)).mul hB

/-- The actual inverse tends to its continuum square-free inverse, with
contact terms retained or sent to zero according to their local limits. -/
theorem sourcedInverse_tendsto {D G : X → Finset J → SpinMatrix} {d g : Finset J → SpinMatrix}
    {W : X → Finset J → Finset J → SpinMatrix} {w : Finset J → Finset J → SpinMatrix}
    (hDG : ∀ᶠ x in l, ∀ S, D x S * G x S = 1)
    (hdg : ∀ S, d S * g S = 1)
    (hG : ∀ S, Tendsto (fun x => G x S) l (𝓝 (g S)))
    (hW : ∀ T S, Tendsto (fun x => W x T S) l (𝓝 (w T S))) :
    Tendsto (fun x => (sourcedKinetic (D x) (W x))⁻¹) l (𝓝 ((sourcedKinetic d w)⁻¹)) := by
  rw [sourcedKinetic_inv d g w hdg]
  apply (finiteResponse_tendsto hG hW).congr'
  exact hDG.mono (fun x hx => (sourcedKinetic_inv (D x) (G x) (W x) hx).symm)

/-- When the contact source limits to the affine single-photon source,
the continuum coefficient is the corresponding noncommutative permutation
sum. It is enough to keep exterior cells amputated and converge at the
fixed regular interior propagators. -/
theorem sourcedResponse_tendsto_orders {D G : X → Finset J → SpinMatrix} {d g : Finset J → SpinMatrix}
    {W : X → Finset J → Finset J → SpinMatrix} (V : J → SpinMatrix) (u : Spinor)
    (hDG : ∀ᶠ x in l, ∀ S, D x S * G x S = 1)
    (hdg : ∀ S, d S * g S = 1) (h₀ : d ∅ = 1)
    (hG : ∀ S, Tendsto (fun x => G x S) l (𝓝 (g S)))
    (hW : ∀ T S, Tendsto (fun x => W x T S) l (𝓝 (affineSource V T S))) :
    Tendsto (fun x => (sourcedKinetic (D x) (W x))⁻¹ *ᵥ (sourceBoundary (J := J) u)) l
      (𝓝 (fun a : SourceRegister J => responseOrders g V u a.2 a.1)) := by
  rw [← affineSourcedInverse_eq_orders d g V u hdg h₀]
  have ht := sourcedInverse_tendsto hDG hdg hG hW
  have hf : Continuous (fun Q : SourceMatrix J => Q *ᵥ (sourceBoundary (J := J) u)) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    apply continuous_finset_sum
    intro j _
    exact ((continuous_apply j).comp (continuous_apply i)).mul continuous_const
  exact hf.continuousAt.tendsto.comp ht

end
end MarkovScattering.ParticleDiracLine
