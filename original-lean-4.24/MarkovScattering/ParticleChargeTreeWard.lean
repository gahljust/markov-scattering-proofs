import MarkovScattering.ParticleSewnLine
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent longitudinal changes on any number of exchanged photon
edges in a finite tensor contraction. No assumptions on graph topology
or factorization of the external tensor are needed for the contraction
theorem.

For a product of charged-line tensors, assign each Lorentz half-edge to its
incident line. At fixed remaining indices and momenta, the other line factors
are constants and each marked line Ward identity kills its corresponding
Ward sum. A rooted line treats the chosen transfer as the distinguished
insertion and holds all other incident vertices fixed up to their Bose
permutation sum. Free inverse identities cancel the internal cuts;
amputated on-shell endpoint spinors cancel the two boundary terms.
A sign change in the orientation of an edge only changes the Ward sum
by a minus sign.

For a single concrete multi-mark observable to supply every endpoint
identity simultaneously, its frozen-index slices must be identified
with these marked line tensors for each choice of the mark. The tensor
contraction theorem assumes this property via its explicit Ward hypotheses.
-/
namespace MarkovScattering.ParticleChargeTreeWard

open scoped BigOperators

noncomputable section

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I]

abbrev EdgeAssignment (E I : Type*) := E → I × I
abbrev Propagators (E I : Type*) := E → I → I → ℂ

/-- Fill the pair at one edge while holding the indices on every other
edge fixed. -/
def fill (e : E) (r : {j : E // j ≠ e} → I × I) (p : I × I) : EdgeAssignment E I :=
  (Equiv.funSplitAt e (I × I)).symm (p,r)

omit [Fintype E] [Fintype I] in
@[simp] theorem fill_self (e : E) (r : {j : E // j ≠ e} → I × I) (p : I × I) :
    fill e r p e = p := by simp [fill, Equiv.funSplitAt, Equiv.piSplitAt]

omit [Fintype E] [Fintype I] in
@[simp] theorem fill_other (e : E) (r : {j : E // j ≠ e} → I × I)
    (p : I × I) (j : E) (hj : j ≠ e) :
    fill e r p j = r ⟨j,hj⟩ := by simp [fill, Equiv.funSplitAt, Equiv.piSplitAt, hj]

/-- All other Lorentz indices are held fixed in each endpoint identity. -/
def EndWard (k : E → I → ℂ) (F : EdgeAssignment E I → ℂ) : Prop :=
  ∀ (e : E) (r : {j : E // j ≠ e} → I × I),
    (∀ b, (∑ a, F (fill e r (a,b)) * k e a) = 0) ∧
    (∀ a, (∑ b, F (fill e r (a,b)) * k e b) = 0)

def contract (D : Propagators E I) (F : EdgeAssignment E I → ℂ) : ℂ :=
  ∑ x, F x * ∏ e, D e (x e).1 (x e).2

private theorem contract_split (e : E) (D : Propagators E I) (F : EdgeAssignment E I → ℂ) :
    contract D F = ∑ r : {j : E // j ≠ e} → I × I,
      ((∑ a, ∑ b, F (fill e r (a,b)) * D e a b) *
        ∏ j : {j : E // j ≠ e}, D j (r j).1 (r j).2) := by
  unfold contract
  let f : EdgeAssignment E I → ℂ := fun x => F x * ∏ j, D j (x j).1 (x j).2
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp (Equiv.funSplitAt e (I × I)).symm f, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  change F (fill e r (a,b)) * (∏ j, D j (fill e r (a,b) j).1 (fill e r (a,b) j).2) = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), fill_self, mul_assoc]
  have hprod : (∏ j ∈ Finset.univ.erase e, D j (fill e r (a,b) j).1 (fill e r (a,b) j).2) =
      ∏ j : {j : E // j ≠ e}, D j (r j).1 (r j).2 := by
    rw [Finset.prod_subtype (p := fun j => j ≠ e) (Finset.univ.erase e) (fun j => by simp)]
    apply Finset.prod_congr rfl
    intro j _
    rw [fill_other e r (a,b) j j.property]
  rw [hprod]

/-- One change of edge propagator is invisible under its two endpoint
identities. The other propagators can already be in arbitrary gauges. -/
theorem contract_change_edge (k : E → I → ℂ) (F : EdgeAssignment E I → ℂ) (hF : EndWard k F)
    (D D' : Propagators E I) (e : E) (a b : I → ℂ)
    (hrest : ∀ j, j ≠ e → D' j = D j)
    (hedge : ∀ i j, D' e i j = D e i j + k e i * b j + a i * k e j) :
    contract D' F = contract D F := by
  rw [contract_split e D', contract_split e D]
  apply Finset.sum_congr rfl
  intro r _
  have hrest' : (∏ j : {j : E // j ≠ e}, D' j (r j).1 (r j).2) =
      ∏ j : {j : E // j ≠ e}, D j (r j).1 (r j).2 :=
    Finset.prod_congr rfl (fun j _ => by rw [hrest j j.property])
  rw [hrest']
  congr 1
  have hL : (∑ i, ∑ j, F (fill e r (i,j)) * (k e i * b j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, (hF e r).1 j, zero_mul]
  have hR : (∑ i, ∑ j, F (fill e r (i,j)) * (a i * k e j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [show ∀ j, F (fill e r (i,j)) * (a i * k e j) =
        a i * (F (fill e r (i,j)) * k e j) by intro; ring]
    rw [← Finset.mul_sum, (hF e r).2 i, mul_zero]
  simp_rw [hedge, mul_add, Finset.sum_add_distrib]
  rw [hL, hR, add_zero, add_zero]

/-- Any collection of independent changes of covariant gauge leaves the
full tensor contraction invariant. -/
theorem contract_gauge_independent (k : E → I → ℂ) (F : EdgeAssignment E I → ℂ)
    (hF : EndWard k F) (D : Propagators E I) (a b : E → I → ℂ) :
    contract (fun e i j => D e i j + k e i * b e j + a e i * k e j) F = contract D F := by
  let changeOn : Finset E → Propagators E I :=
    fun s e i j => if e ∈ s then D e i j + k e i * b e j + a e i * k e j else D e i j
  have h (s : Finset E) : contract (changeOn s) F = contract D F := by
    induction s using Finset.induction_on with
    | empty => simp [changeOn]
    | insert e s he ih =>
      rw [← ih]
      apply contract_change_edge k F hF (changeOn s) (changeOn (insert e s)) e (a e) (b e)
      · intro j hj
        simp [changeOn, hj]
      · intro i j
        simp [changeOn, he]
  simpa [changeOn] using h Finset.univ

section LineFactors

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_local_product (x : V) (G : I → V → ℂ) (k : I → ℂ) (i₀ : I)
    (hfix : ∀ i v, v ≠ x → G i v = G i₀ v) (hlocal : (∑ i, G i x * k i) = 0) :
    (∑ i, (∏ v, G i v) * k i) = 0 := by
  let c := ∏ v ∈ Finset.univ.erase x, G i₀ v
  have hprod (i : I) : (∏ v, G i v) * k i = c * (G i x * k i) := by
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ x)]
    have hr : (∏ v ∈ Finset.univ.erase x, G i v) = c := by
      apply Finset.prod_congr rfl
      intro v hv
      exact hfix i v (Finset.mem_erase.mp hv).1
    rw [hr, mul_assoc]
  simp_rw [hprod]
  rw [← Finset.mul_sum, hlocal, mul_zero]

omit [Fintype E] in
/-- A product of line tensors obeys endpoint Ward when the owner of each
Lorentz index obeys its line Ward while the other lines are held fixed.
This condition is at fixed momenta and fixed remaining open indices. -/
theorem line_product_endWard (k : E → I → ℂ) (owner : E → Bool → V)
    (J : V → EdgeAssignment E I → ℂ)
    (hfixL : ∀ e r a b v, v ≠ owner e false →
      J v (fill e r (a,b)) = J v (fill e r (b,b)))
    (hfixR : ∀ e r a b v, v ≠ owner e true →
      J v (fill e r (a,b)) = J v (fill e r (a,a)))
    (hlocalL : ∀ e r b, ∑ a, J (owner e false) (fill e r (a,b)) * k e a = 0)
    (hlocalR : ∀ e r a, ∑ b, J (owner e true) (fill e r (a,b)) * k e b = 0) :
    EndWard k (fun x => ∏ v, J v x) := by
  intro e r
  constructor
  · intro b
    exact sum_local_product (owner e false) (fun a v => J v (fill e r (a,b)))
      (k e) b (fun a v hv => hfixL e r a b v hv) (hlocalL e r b)
  · intro a
    exact sum_local_product (owner e true) (fun b v => J v (fill e r (a,b)))
      (k e) a (fun b v hv => hfixR e r a b v hv) (hlocalR e r a)

end LineFactors

/-- The actual positively implemented marked Dirac current supplies the
local Ward sum when an incident exchange is selected as the marked vertex.
The other vertices may in particular be fixed-index ends of other exchanges. -/
theorem marked_line_endWard {n : ℕ}
    (L : ParticleSewnLine.Line) (k : ParticleDiracLine.Momentum)
    (q e : Fin n → ParticleDiracLine.Momentum)
    (hL : L.OnShell) (hend : L.initial + (∑ i, q i) + k = L.final)
    (hreg : ParticleSewnLine.Regular L k q) :
    (∑ i, ParticleSewnLine.current L k q e i * k i) = 0 := by
  rw [ParticleSewnLine.current_eval]
  exact ParticleSewnLine.currentMap_ward _ _ _ _ hL hend hreg

section Aligned

/-- Contravariant transfer and two propagator tensors in a frame in which
the spatial transfer lies on the last axis. The overall QED phase is
common to both tensors and has been suppressed. -/
def alignedMomentum (ω κ : ℂ) : Fin 4 → ℂ := ![ω,0,0,κ]

def alignedFeynman (ω κ : ℂ) : Fin 4 → Fin 4 → ℂ :=
  !![(ω^2-κ^2)⁻¹,0,0,0; 0,(κ^2-ω^2)⁻¹,0,0; 0,0,(κ^2-ω^2)⁻¹,0; 0,0,0,-(ω^2-κ^2)⁻¹]

def alignedCoulomb (ω κ : ℂ) : Fin 4 → Fin 4 → ℂ :=
  !![-(κ^2)⁻¹,0,0,0; 0,(κ^2-ω^2)⁻¹,0,0; 0,0,(κ^2-ω^2)⁻¹,0; 0,0,0,0]

def alignedLongitudinal (ω κ : ℂ) : Fin 4 → ℂ :=
  ![-ω/(2*κ^2*(ω^2-κ^2)),0,0,1/(2*κ*(ω^2-κ^2))]

/-- The Coulomb and Feynman matrices differ by two longitudinal rank-one
terms at every regular transfer in the aligned frame. -/
theorem alignedCoulomb_eq (ω κ : ℂ) (hκ : κ ≠ 0) (hreg : ω^2-κ^2 ≠ 0) (i j : Fin 4) :
    alignedCoulomb ω κ i j =
      alignedFeynman ω κ i j +
        alignedMomentum ω κ i * alignedLongitudinal ω κ j +
        alignedLongitudinal ω κ i * alignedMomentum ω κ j := by
  fin_cases i <;> fin_cases j <;>
    simp [alignedCoulomb, alignedFeynman, alignedMomentum, alignedLongitudinal] <;>
    field_simp [hκ,hreg] <;> ring

omit [Fintype I] in
/-- Every exchanged edge may be put in its own aligned frame. Given the
corresponding endpoint Ward identities, Feynman and Coulomb exchange agree
for the full finite tensor contraction. -/
theorem contract_alignedCoulomb_eq_Feynman (ω κ : E → ℂ)
    (hκ : ∀ e, κ e ≠ 0) (hreg : ∀ e, ω e^2-κ e^2 ≠ 0)
    (F : EdgeAssignment E (Fin 4) → ℂ) (hF : EndWard (fun e => alignedMomentum (ω e) (κ e)) F) :
    contract (fun e => alignedCoulomb (ω e) (κ e)) F =
      contract (fun e => alignedFeynman (ω e) (κ e)) F := by
  have he : (fun e => alignedCoulomb (ω e) (κ e)) =
      (fun e i j => alignedFeynman (ω e) (κ e) i j +
        alignedMomentum (ω e) (κ e) i * alignedLongitudinal (ω e) (κ e) j +
        alignedLongitudinal (ω e) (κ e) i * alignedMomentum (ω e) (κ e) j) := by
    funext e i j
    exact alignedCoulomb_eq _ _ (hκ e) (hreg e) i j
  rw [he]
  exact contract_gauge_independent _ F hF _ _ _

end Aligned

end
end MarkovScattering.ParticleChargeTreeWard
