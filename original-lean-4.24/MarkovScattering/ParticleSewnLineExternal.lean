import MarkovScattering.ParticleSewnLine
import MarkovScattering.ParticleDiracLineCompton

/-!
For an arbitrary finite set of incident photons the algebraic Ward argument
is per assignment. Fix a label a and the line to which it is assigned.
Include the virtual exchange among that line's other labels, with its fixed
signed transfer. Hold the order of all these other vertices fixed. The sum
over every insertion position of a belongs to `orderedPhoton_ward`: replacing
its polarization by k_a gives D(P+k_a)-D(P) at the insertion split. The two
inverse identities cancel adjacent splits. The endpoint terms vanish by
the incoming and outgoing Dirac equations. Every full order occurs once
in this partition of orders, because deleting a determines the remaining
order and its position uniquely. The product and the scalar factor for the
opposite line are fixed throughout. The exchange momentum depends on the
label assignment and the momenta alone, so the Ward replacement leaves it
fixed. Therefore the Ward cancellation survives each exchange component,
the assignment sum, and subtraction of the crossed fermion pairing.

The all-order re-marking of the actual `photonObserve` schedule still needs
a Lean identification of its individually marked ordered product with
the full chronological product, at every index. The existing
`photonOrderEquiv` provides the permutation bijection, not this equality
of matrix products and intermediate momenta. This module verifies the
cut invariance for a fixed full matrix sequence, the two-vertex re-marking,
and the subsequent Ward assembly. The unconditional sewn endpoints here
have one incident external photon in total.
-/

namespace MarkovScattering.ParticleSewnLine

open scoped BigOperators Matrix
open ParticleDiracLine

noncomputable section

/-- For a fixed chronological sequence, moving the factorization cut
does not change the contracted noncommuting product. -/
theorem full_product_cut_invariant {n : ℕ} (G H : Fin (n+1) → SpinMatrix)
    (V W : Fin n → SpinMatrix) (u v : Spinor)
    (hstep : ∀ j : Fin n, W j * H j.castSucc = G j.succ * V j)
    (i : Fin (n+1)) :
    outgoing H W v i ⬝ᵥ incoming G V u i =
      outgoing H W v 0 ⬝ᵥ incoming G V u 0 := by
  refine Fin.induction rfl (fun j ih => ?_) i
  rw [incoming_succ, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← hstep j, ← Matrix.vecMul_vecMul,
    ← outgoing_castSucc, ih]

/-- In the two-vertex line the actual phase observation is independent of
which photon is distinguished. This compares the two Markov readings by
reducing both to the same two local Dirac products. -/
theorem two_photon_remark (m : ℂ) (p k q e ε : Momentum) (u v : Spinor) :
    photonObserve (n := 1) m p k (fun _ => q) (fun _ => e) ε u v =
      photonObserve (n := 1) m p q (fun _ => k) (fun _ => ε) e u v := by
  rw [photonObserve_two, photonObserve_two, add_comm]

/-- Longitudinal external polarization on the side that has exactly one
incident photon. The exchanged polarization is arbitrary. -/
theorem currentMap_one_incident_ward {n : ℕ} (hn : n = 1)
    (L : Line) (k : Momentum) (q : Fin n → Momentum) (ε : Momentum)
    (hL : L.OnShell) (hend : L.initial + (∑ i, q i) + k = L.final)
    (hq : virtuality (L.initial + ∑ i, q i) L.mass ≠ 0)
    (hk : virtuality (L.initial + k) L.mass ≠ 0) :
    currentMap L k q q ε = 0 := by
  subst n
  have hfun : q = fun _ => q 0 := funext (fun i => congrArg q (Subsingleton.elim i 0))
  rw [hfun] at hend hq ⊢
  simp only [Fintype.sum_unique] at hend hq
  change L.charge * photonObserve L.mass L.initial k (fun _ : Fin 1 => q 0)
    (fun _ => L.charge • q 0) ε L.source L.sink = 0
  rw [two_photon_remark, photonObserve_eq_line]
  have hp : L.sink ᵥ* freeKinetic (L.initial + (∑ i : Fin 1, k) + q 0) L.mass = 0 := by
    simp only [Fintype.sum_unique]
    rw [show L.initial + k + q 0 = L.final by rw [add_right_comm, hend]]
    exact hL.2
  have hbefore (σ : Equiv.Perm (Fin 1)) (i : Fin 1) :
      virtuality (prefixMomentum L.initial ((fun _ : Fin 1 => k) ∘ σ) i.succ) L.mass ≠ 0 := by
    have he : i.succ = Fin.last 1 := by have hi : i = 0 := Subsingleton.elim _ _; subst i; rfl
    rw [he, prefixMomentum_last]
    simpa using hk
  have hafter (σ : Equiv.Perm (Fin 1)) (i : Fin 1) :
      virtuality (prefixMomentum L.initial ((fun _ : Fin 1 => k) ∘ σ) i.castSucc + q 0) L.mass ≠ 0 := by
    have he : i.castSucc = 0 := by have hi : i = 0 := Subsingleton.elim _ _; subst i; rfl
    rw [he, prefixMomentum_zero]
    exact hq
  rw [show L.charge • q 0 = (0 : Momentum) + L.charge • q 0 by simp, photonLine_add_scaled]
  have hz : photonLine L.mass L.initial (q 0) (fun _ : Fin 1 => k) (fun _ => ε) 0 L.source L.sink = 0 := by
    simp [photonLine, orderedPhotonTerm, slash]
  rw [hz, photonLine_ward _ _ _ _ _ _ _ hL.1 hp hbefore hafter]
  simp

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
/-- A singleton assignment contributes zero when its unique incident
polarization is replaced by its own momentum. -/
theorem assignedCurrent_singleton_external_ward (L : Line) (k : Momentum)
    (q : J → Momentum) (S : Finset J) (hS : S.card = 1)
    (hL : L.OnShell) (hend : L.initial + (∑ j ∈ S, q j) + k = L.final)
    (hreg : SubsetRegular L k q S) :
    assignedCurrent L k q q S = 0 := by
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  funext i
  change currentMap L k (q ∘ subsetLabels S) (q ∘ subsetLabels S) (Pi.single i 1) = 0
  apply currentMap_one_incident_ward ((Fintype.card_coe S).trans hS) _ _ _ _ hL
  · simpa only [sum_subsetLabels] using hend
  · simpa only [sum_subsetLabels] using hreg.1 S (Finset.Subset.refl S) hs
  · simpa using hreg.2 ∅ (Finset.empty_ssubset.mpr hs)

omit [Fintype J] [DecidableEq J] in
/-- The polarization data of unassigned labels are irrelevant to a line. -/
theorem assignedCurrent_congr_polarizations (L : Line) (k : Momentum)
    (q e e' : J → Momentum) (S : Finset J) (he : ∀ j ∈ S, e j = e' j) :
    assignedCurrent L k q e S = assignedCurrent L k q e' S := by
  have hfun : e ∘ subsetLabels S = e' ∘ subsetLabels S :=
    funext (fun i => he _ (subsetLabels_mem S i))
  unfold assignedCurrent
  rw [hfun]

omit [Fintype J] in
/-- For any finite ambient label set, a selected singleton side obeys the
external Ward replacement while arbitrary other polarizations are retained. -/
theorem assignedCurrent_marked_singleton_ward (L : Line) (k : Momentum)
    (q e : J → Momentum) (j : J) (hL : L.OnShell)
    (hend : L.initial + q j + k = L.final)
    (hreg : SubsetRegular L k q {j}) :
    assignedCurrent L k q (Function.update e j (q j)) {j} = 0 := by
  rw [assignedCurrent_congr_polarizations L k q _ q {j}]
  · apply assignedCurrent_singleton_external_ward _ _ _ _ (Finset.card_singleton j) hL _ hreg
    simpa using hend
  · intro a ha
    have he : a = j := Finset.mem_singleton.mp ha
    subst a
    simp

/-- The only per-line input needed to obtain an arbitrary incident Ward
identity is the Ward cancellation on assignments containing that label.
The exchange momentum, opposite line, and global partition set are unchanged. -/
theorem sewn_externalWard_of_assignments (ξ : ℂ) (L R : Line)
    (q e : J → Momentum) (j : J)
    (hL : ∀ S, j ∈ S →
      assignedCurrent L (transfer L q S) q (Function.update e j (q j)) S = 0)
    (hR : ∀ S : Finset J, j ∈ Sᶜ →
      assignedCurrent R (-transfer L q S) q (Function.update e j (q j)) Sᶜ = 0) :
    sewn ξ L R q (Function.update e j (q j)) = 0 := by
  unfold sewn
  apply Finset.sum_eq_zero
  intro S _
  by_cases hj : j ∈ S
  · simp [exchange, longitudinal, hL S hj]
  · simp [exchange, longitudinal, hR S (Finset.mem_compl.mpr hj)]

/-- A single real external label, with either line permitted to emit it.
Both assignments vanish separately in the Ward replacement. -/
theorem sewn_one_incident_external_ward [Unique J] (ξ : ℂ) (L R : Line) (q : J → Momentum)
    (hmom : L.initial + R.initial + (∑ j, q j) = L.final + R.final)
    (hL : L.OnShell) (hR : R.OnShell)
    (hregL : ∀ S, SubsetRegular L (transfer L q S) q S)
    (hregR : ∀ S, SubsetRegular R (-transfer L q S) q Sᶜ) :
    sewn ξ L R q q = 0 := by
  unfold sewn
  apply Finset.sum_eq_zero
  intro S _
  by_cases he : S = ∅
  · have hcard : (Sᶜ).card = 1 := by simp [he]
    have hr : assignedCurrent R (-transfer L q S) q q Sᶜ = 0 := by
      apply assignedCurrent_singleton_external_ward _ _ _ _ hcard hR _ (hregR S)
      simpa only [sum_subsetLabels] using transfer_ends_right L R q S hmom
    simp [hr, exchange, longitudinal]
  · have hs : S = Finset.univ := by
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      exact Finset.eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx)
    have hcard : S.card = 1 := by simp [hs]
    have hl : assignedCurrent L (transfer L q S) q q S = 0 := by
      apply assignedCurrent_singleton_external_ward _ _ _ _ hcard hL _ (hregL S)
      simpa only [sum_subsetLabels] using transfer_ends_left L q S
    simp [hl, exchange, longitudinal]

/-- The one-incident Ward identity persists for the direct-minus-crossed
amplitude. Both routed pairings have their own electron pole hypotheses. -/
theorem sewnAntisym_one_incident_external_ward [Unique J] (ξ : ℂ) (L R : Line)
    (q : J → Momentum) (hm : L.mass = R.mass)
    (hmom : L.initial + R.initial + (∑ j, q j) = L.final + R.final)
    (hL : L.OnShell) (hR : R.OnShell)
    (hregL : ∀ S, SubsetRegular L (transfer L q S) q S)
    (hregR : ∀ S, SubsetRegular R (-transfer L q S) q Sᶜ)
    (hcrossL : ∀ S, SubsetRegular (L.withFinal R) (transfer (L.withFinal R) q S) q S)
    (hcrossR : ∀ S, SubsetRegular (R.withFinal L) (-transfer (L.withFinal R) q S) q Sᶜ) :
    sewnAntisym ξ L R q q = 0 := by
  unfold sewnAntisym
  rw [sewn_one_incident_external_ward ξ L R q hmom hL hR hregL hregR]
  have hc : (L.withFinal R).initial + (R.withFinal L).initial + (∑ j, q j) =
      (L.withFinal R).final + (R.withFinal L).final := by
    simpa only [Line.withFinal, add_comm R.final L.final] using hmom
  rw [sewn_one_incident_external_ward ξ (L.withFinal R) (R.withFinal L) q hc
    (L.withFinal_onShell R hm hL hR) (R.withFinal_onShell L hm.symm hR hL) hcrossL hcrossR]
  exact sub_zero 0


end
end MarkovScattering.ParticleSewnLine
