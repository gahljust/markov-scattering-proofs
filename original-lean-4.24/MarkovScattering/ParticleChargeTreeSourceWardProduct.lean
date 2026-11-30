import MarkovScattering.ParticleChargeTreeSourceWard
import MarkovScattering.ParticleChargeTreeWard

/-! Sourced open line products satisfy the simultaneous tensor Ward
hypotheses whenever the frozen-index slices use their incident vertex. -/
namespace MarkovScattering.ParticleChargeTreeWard

open ParticleDiracLine
open scoped BigOperators Matrix

noncomputable section

/-- An amputated line with fixed routing and prepared boundary spinors.
Its photon vertices are supplied separately. -/
structure SourceLineData (A : Type*) where
  m : ℂ
  p : Momentum
  q : A → Momentum
  u : Spinor
  v : Spinor

variable {A : Type*} [Fintype A] [DecidableEq A]

def SourceLineData.read (L : SourceLineData A) (V : A → SpinMatrix) : ℂ :=
  sourcedLine L.m L.p L.q V L.u L.v

def SourceLineData.Valid (L : SourceLineData A) : Prop :=
  (freeKinetic L.p L.m *ᵥ L.u = 0) ∧
  (L.v ᵥ* freeKinetic (sourceMomentum L.p L.q Finset.univ) L.m = 0) ∧
  (∀ S, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum L.p L.q S) L.m ≠ 0)

/-- A frozen-index sourced line obeys the Ward test also in the common
exchange orientation, which can be opposite to its directed transfer. -/
theorem SourceLineData.basis_ward (L : SourceLineData A) (hL : L.Valid) (j : A)
    (c s : ℂ) (k : Momentum) (hs : s ≠ 0) (hk : L.q j = s • k) (V : A → SpinMatrix) :
    (∑ i : Fin 4, L.read (Function.update V j (c • slash (Pi.single i 1))) * k i) = 0 := by
  have h := sourcedPolarization_basis_ward j L.m c L.p L.q V L.u L.v hL.1 hL.2.1 hL.2.2
  change (∑ i : Fin 4, L.read (Function.update V j (c • slash (Pi.single i 1))) * L.q j i) = 0 at h
  rw [hk] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have he : (∑ i : Fin 4, L.read (Function.update V j (c • slash (Pi.single i 1))) * (s*k i)) =
      s * ∑ i : Fin 4, L.read (Function.update V j (c • slash (Pi.single i 1))) * k i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, mul_eq_zero] at h
  exact h.resolve_left hs

variable {E W : Type*} [DecidableEq E] [Fintype W] [DecidableEq W]

/-- Each owner is evaluated by the very same canonical sourced line
regardless of which half-edge is tested. Independent tensor slices hold the
other lines fixed and insert the matching basis vertex at the incident
label. Each endpoint may use its own nonzero orientation scale. -/
theorem sourced_line_product_endWard
    (k : E → Momentum) (owner : E → Bool → W)
    {Labels : W → Type*} [∀ w, Fintype (Labels w)] [∀ w, DecidableEq (Labels w)]
    (label : ∀ e b, Labels (owner e b))
    (c s : E → Bool → ℂ) (hs : ∀ e b, s e b ≠ 0)
    (L : ∀ w, SourceLineData (Labels w)) (hL : ∀ w, (L w).Valid)
    (hk : ∀ e b, (L (owner e b)).q (label e b) = s e b • k e)
    (V : ∀ w, EdgeAssignment E (Fin 4) → Labels w → SpinMatrix)
    (hfixL : ∀ e r a b w, w ≠ owner e false → V w (fill e r (a,b)) = V w (fill e r (b,b)))
    (hfixR : ∀ e r a b w, w ≠ owner e true → V w (fill e r (a,b)) = V w (fill e r (a,a)))
    (hopenL : ∀ e r b, ∃ base : Labels (owner e false) → SpinMatrix, ∀ a,
      V (owner e false) (fill e r (a,b)) =
        Function.update base (label e false) (c e false • slash (Pi.single a 1)))
    (hopenR : ∀ e r a, ∃ base : Labels (owner e true) → SpinMatrix, ∀ b,
      V (owner e true) (fill e r (a,b)) =
        Function.update base (label e true) (c e true • slash (Pi.single b 1))) :
    EndWard k (fun x => ∏ w, (L w).read (V w x)) := by
  apply line_product_endWard k owner (fun w x => (L w).read (V w x))
  · intro e r a b w hw
    rw [hfixL e r a b w hw]
  · intro e r a b w hw
    rw [hfixR e r a b w hw]
  · intro e r b
    obtain ⟨base,hbase⟩ := hopenL e r b
    simp_rw [hbase]
    exact (L (owner e false)).basis_ward (hL _) _ _ _ _ (hs e false) (hk e false) base
  · intro e r a
    obtain ⟨base,hbase⟩ := hopenR e r a
    simp_rw [hbase]
    exact (L (owner e true)).basis_ward (hL _) _ _ _ _ (hs e true) (hk e true) base

end
end MarkovScattering.ParticleChargeTreeWard
