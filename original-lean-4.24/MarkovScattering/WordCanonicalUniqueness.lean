import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Field

/-! # Rational uniqueness from transverse simple-pole residues -/

namespace MarkovScattering.WordCanonicalUniqueness

open Polynomial Filter
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- A facet slack restricted to a transverse affine line. -/
def factor (s r : ι → ℝ) (i : ι) : Polynomial ℝ :=
  C (s i) * (X - C (r i))

omit [DecidableEq ι] in
theorem eval_factor (s r : ι → ℝ) (i : ι) (x : ℝ) :
    (factor s r i).eval x = s i * (x - r i) := by simp [factor]

def denominator (F : Finset ι) (s r : ι → ℝ) : Polynomial ℝ :=
  ∏ i ∈ F, factor s r i

/-- The rational candidate, evaluated away from the facet hyperplanes. -/
def candidate (F : Finset ι) (s r : ι → ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  p.eval x / (denominator F s r).eval x

/-- Residue in the convention of multiplying by the vanishing slack. -/
def residue (F : Finset ι) (s r : ι → ℝ) (p : Polynomial ℝ) (i : ι) : ℝ :=
  p.eval (r i) / (denominator (F.erase i) s r).eval (r i)

omit [DecidableEq ι] in
theorem eval_denominator_ne {F : Finset ι} {s r : ι → ℝ} {x : ℝ}
    (hs : ∀ i ∈ F, s i ≠ 0) (hr : ∀ i ∈ F, x ≠ r i) :
    (denominator F s r).eval x ≠ 0 := by
  simp only [denominator, eval_prod, eval_factor]
  exact Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (hs i hi) (sub_ne_zero.mpr (hr i hi))

private theorem erase_denominator_ne {F : Finset ι} {s r : ι → ℝ}
    (hs : ∀ i ∈ F, s i ≠ 0) (hr : Set.InjOn r F) {i : ι} (hi : i ∈ F) :
    (denominator (F.erase i) s r).eval (r i) ≠ 0 := by
  apply eval_denominator_ne
  · intro j hj
    exact hs j (Finset.mem_of_mem_erase hj)
  · intro j hj he
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    exact hne (hr hj' hi he.symm)

/-- The algebraic residue is the actual limit of the slack times the candidate. -/
theorem tendsto_slack_mul_candidate {F : Finset ι} {s r : ι → ℝ}
    (hs : ∀ i ∈ F, s i ≠ 0) (hr : Set.InjOn r F) {i : ι} (hi : i ∈ F)
    (p : Polynomial ℝ) {α : Type*} {l : Filter α} {x : α → ℝ}
    (hx : Tendsto x l (𝓝 (r i))) (hne : ∀ᶠ a in l, x a ≠ r i) :
    Tendsto (fun a => (factor s r i).eval (x a) * candidate F s r p (x a)) l
      (𝓝 (residue F s r p i)) := by
  have hroot := erase_denominator_ne hs hr hi
  have hcont := (p.continuousAt.tendsto.comp hx).div
    ((denominator (F.erase i) s r).continuousAt.tendsto.comp hx) hroot
  change Tendsto (fun a => p.eval (x a) / (denominator (F.erase i) s r).eval (x a)) l
    (𝓝 (residue F s r p i)) at hcont
  apply hcont.congr'
  filter_upwards [hne] with a ha
  have hfi : (factor s r i).eval (x a) ≠ 0 := by
    rw [eval_factor]
    exact mul_ne_zero (hs i hi) (sub_ne_zero.mpr ha)
  have hprod : denominator F s r = factor s r i * denominator (F.erase i) s r :=
    (Finset.mul_prod_erase _ _ hi).symm
  rw [candidate, hprod, eval_mul, ← mul_div_assoc, mul_div_mul_left _ _ hfi]

/-- Distinct transverse residues determine the numerator of degree below the
pole count. The degree hypothesis excludes polynomial contact terms. -/
theorem numerator_eq_of_residues {F : Finset ι} {s r : ι → ℝ}
    (hs : ∀ i ∈ F, s i ≠ 0) (hr : Set.InjOn r F) {p q : Polynomial ℝ}
    (hp : p.natDegree < F.card) (hq : q.natDegree < F.card)
    (he : ∀ i ∈ F, residue F s r p i = residue F s r q i) :
    p = q := by
  classical
  by_contra hne
  have hne' : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsubset : (F.image r).val ⊆ (p - q).roots := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
    have h := he i hi
    unfold residue at h
    rw [div_left_inj' (erase_denominator_ne hs hr hi)] at h
    exact (Polynomial.mem_roots hne').mpr (by simp [Polynomial.IsRoot, h])
  have hcard := Polynomial.card_le_degree_of_subset_roots hsubset
  rw [Finset.card_image_of_injOn hr] at hcard
  have hd := Polynomial.natDegree_sub_le p q
  omega

/-- Adding a contact term preserves every residue, so the degree condition has
mathematical content. -/
theorem add_contact_same_residue (F : Finset ι) (s r : ι → ℝ)
    (p contact : Polynomial ℝ) {i : ι} (hi : i ∈ F) :
    residue F s r (p + denominator F s r * contact) i = residue F s r p i := by
  have hz : (denominator F s r).eval (r i) = 0 := by
    simp only [denominator, eval_prod, eval_factor]
    exact Finset.prod_eq_zero hi (by simp)
  simp [residue, hz]

omit [DecidableEq ι] in
theorem add_contact_changes_candidate {F : Finset ι} {s r : ι → ℝ}
    (p contact : Polynomial ℝ) {x : ℝ} (h : (denominator F s r).eval x ≠ 0) :
    candidate F s r (p + denominator F s r * contact) x =
      candidate F s r p x + contact.eval x := by
  simp only [candidate, eval_add, eval_mul, add_div, mul_div_cancel_left₀ _ h]

end
end MarkovScattering.WordCanonicalUniqueness
