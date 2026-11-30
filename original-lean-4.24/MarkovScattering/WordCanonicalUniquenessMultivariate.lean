import MarkovScattering.WordCanonicalUniquenessGeneric
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # A multivariate numerator is determined on the interior slice by its facet residues -/

namespace MarkovScattering.WordCanonicalUniqueness

open Polynomial WordGeometry WordPlanarTrees WordResidue
open scoped BigOperators

noncomputable section

variable {m : ℕ}

/-- Substitute the affine line into the multivariate numerator. -/
def restrictNumerator (y v : Fin m → ℝ) (p : MvPolynomial (Fin m) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (y i) + Polynomial.C (v i) * X) p

theorem eval_restrictNumerator (y v : Fin m → ℝ) (p : MvPolynomial (Fin m) ℝ) (t : ℝ) :
    (restrictNumerator y v p).eval t = MvPolynomial.eval (linePoint y v t) p := by
  unfold restrictNumerator
  rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext r
    simp
  rw [hC]
  have hvar : (fun i : Fin m => Polynomial.evalRingHom t
      (Polynomial.C (y i) + Polynomial.C (v i) * X)) = linePoint y v t := by
    funext i
    simp only [Polynomial.coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X, linePoint]
    ring
  rw [hvar]
  rfl

private theorem affineVariable_degree (a b : ℝ) :
    (Polynomial.C a + Polynomial.C b * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)

/-- Restricting a total-degree-bounded multivariate numerator to an affine
line does not introduce a contact term of higher degree. -/
theorem restrictNumerator_degree (y v : Fin m → ℝ) (p : MvPolynomial (Fin m) ℝ) :
    (restrictNumerator y v p).natDegree ≤ p.totalDegree := by
  unfold restrictNumerator
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  unfold Finsupp.prod
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    Polynomial.natDegree_pow_le_of_le (d i) (affineVariable_degree (y i) (v i))))
  simpa only [mul_one] using MvPolynomial.le_totalDegree hd

def multivariateCandidate (c : Finset (Fin m) → ℝ) (p : MvPolynomial (Fin m) ℝ)
    (z : Fin m → ℝ) : ℝ :=
  MvPolynomial.eval z p / ∏ I ∈ facets m, slack c z I

/-- At a generic point of each facet hyperplane in the affine slice, the
regularized candidate has the independently given product of lower factors.
The condition describes algebraic facet data on that hyperplane. -/
def HasFactorizedFacetData (c : Finset (Fin m) → ℝ) (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ I ∈ facets m, ∀ z, z ∈ slice c → slack c z I = 0 →
    (∀ U, U.Nonempty → U ⊂ Finset.univ → U ≠ I → slack c z U ≠ 0) →
    MvPolynomial.eval z p / (∏ J ∈ (facets m).erase I, slack c z J) =
      MarkovScattering.rootOrderSum (slack c z) I *
        MarkovScattering.rootOrderSum (contractedSlack (slack c z) I) (Finset.univ \ I)

private theorem eval_subset_denominator (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (hs : ∀ I ∈ facets m, slope v I ≠ 0) (S : Finset (Finset (Fin m)))
    (hsub : S ⊆ facets m) (t : ℝ) :
    (denominator S (slope v) (root c y v)).eval t = ∏ I ∈ S, slack c (linePoint y v t) I := by
  simp only [denominator, eval_prod]
  exact Finset.prod_congr rfl fun I hI => eval_factor_eq_slack c y v I (hs I (hsub hI)) t

/-- The scalar planar amplitude is the unique admissible rational function
on the interior of the positive affine slice, given the facet denominator,
the bound that excludes contact terms, and independent lower-factor data. -/
theorem multivariateCandidate_eq_amplitude (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (p : MvPolynomial (Fin m) ℝ) (hdeg : p.totalDegree < (facets m).card)
    (hres : HasFactorizedFacetData c p)
    (y : Fin m → ℝ) (hy : y ∈ slice c) (hi : InInterior c y) :
    multivariateCandidate c p y = amplitude (slack c y) Finset.univ := by
  obtain ⟨v, hsum, hs, hroot, hreg⟩ := exists_factorization_line hm c y hc hi
  have hres' (I : Finset (Fin m)) (hI : I ∈ facets m) :
      residue (facets m) (slope v) (root c y v) (restrictNumerator y v p) I =
        factorizedResidue c y v I := by
    let z := linePoint y v (root c y v I)
    have hz : z ∈ slice c := linePoint_mem_slice c y v hy hsum _
    have hzero : slack c z I = 0 := by
      change slack c (linePoint y v (root c y v I)) I = 0
      rw [← eval_factor_eq_slack c y v I (hs I hI), eval_factor, sub_self, mul_zero]
    unfold residue factorizedResidue
    rw [eval_restrictNumerator, eval_subset_denominator c y v hs _ (Finset.erase_subset _ _)]
    exact hres I hI z hz hzero (hreg I hI)
  have hp := unique_line_from_factorized_residues hm c y v hs hroot hreg
    (restrictNumerator y v p) ((restrictNumerator_degree y v p).trans_lt hdeg) hres'
  have hyzero : linePoint y v 0 = y := by funext i; simp [linePoint]
  have hne (I : Finset (Fin m)) (hI : I ∈ facets m) : (0 : ℝ) ≠ root c y v I := by
    obtain ⟨hIn, hIp, hIc⟩ := (mem_facets I).mp hI
    have hv : 0 < slack c y I := hi I hIn hIp hIc
    intro H
    apply hv.ne'
    rw [← hyzero, ← eval_factor_eq_slack c y v I (hs I hI), eval_factor, ← H, sub_self, mul_zero]
  calc
    multivariateCandidate c p y = candidate (facets m) (slope v) (root c y v)
        (restrictNumerator y v p) 0 := by
      unfold multivariateCandidate candidate
      rw [eval_restrictNumerator, eval_subset_denominator c y v hs _ (Finset.Subset.refl _), hyzero]
    _ = _ := by rw [hp, treeNumerator_candidate_eq c y v hs hne, hyzero]

/-- The multivariate characterization applies to the normalized true word
return, with the same independent facet data and degree bound. -/
theorem multivariateCandidate_eq_normalized_return (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (p : MvPolynomial (Fin m) ℝ) (hdeg : p.totalDegree < (facets m).card)
    (hres : HasFactorizedFacetData c p)
    (y : Fin m → ℝ) (hy : ∑ i, y i = scale c) (hi : InInterior c y) :
    multivariateCandidate c p y =
      (MarkovScattering.planarReturn hm c y hc hy hi - 1) / scale c ^ (m - 1) := by
  rw [multivariateCandidate_eq_amplitude hm c hc p hdeg hres y hy hi,
    MarkovScattering.planar_trace_return_eq_tree_amplitude,
    add_comm 1, add_sub_cancel_right, mul_comm (scale c ^ (m - 1)),
    mul_div_cancel_right₀ _ (pow_ne_zero _ (scale_pos c hm hc).ne')]

end
end MarkovScattering.WordCanonicalUniqueness
