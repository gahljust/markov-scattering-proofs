import MarkovScattering.WordCanonicalUniquenessResidue

/-! # Generic transverse directions through the interior of the positive slice -/

namespace MarkovScattering.WordCanonicalUniqueness

open Polynomial WordGeometry WordPlanarTrees
open scoped BigOperators

noncomputable section

private theorem finite_linear_avoidance {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset (V →ₗ[ℝ] ℝ)) (h : ∀ L ∈ S, L ≠ 0) :
    ∃ v, ∀ L ∈ S, L v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert L S hnot ih =>
    obtain ⟨x, hx⟩ := ih (fun M hM => h M (Finset.mem_insert_of_mem hM))
    have hL := h L (Finset.mem_insert_self L S)
    obtain ⟨z, hz⟩ : ∃ z, L z ≠ 0 := by
      by_contra! hh
      apply hL
      ext v
      exact hh v
    letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
    obtain ⟨t, ht⟩ := ((insert L S).image (fun M => -M x / M z)).exists_notMem
    refine ⟨x + t • z, ?_⟩
    intro M hM hzero
    change M (x + t • z) = 0 at hzero
    rw [map_add, map_smul, smul_eq_mul] at hzero
    by_cases hMz : M z = 0
    · have hMS : M ∈ S := by
        rcases Finset.mem_insert.mp hM with he | he
        · exact (hz (he ▸ hMz)).elim
        · exact he
      apply hx M hMS
      simpa [hMz] using hzero
    · apply ht
      refine Finset.mem_image.mpr ⟨M, hM, ?_⟩
      symm
      rw [eq_div_iff hMz]
      linarith only [hzero]

variable {m : ℕ}

def properSubsets (m : ℕ) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun U => U.Nonempty ∧ U ≠ Finset.univ

theorem mem_properSubsets (I : Finset (Fin m)) :
    I ∈ properSubsets m ↔ I.Nonempty ∧ I ≠ Finset.univ := by
  classical
  simp [properSubsets]

private theorem facets_subset_properSubsets : facets m ⊆ properSubsets m := by
  intro I hI
  exact (mem_properSubsets I).mpr ⟨(mem_facets I).mp hI |>.1, (mem_facets I).mp hI |>.2.1⟩

private def slopeMap (I : Finset (Fin m)) : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ I, LinearMap.proj i

private theorem slopeMap_apply (I : Finset (Fin m)) (v : Fin m → ℝ) :
    slopeMap I v = slope v I := by simp [slopeMap, slope]

private def tangent (m : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  LinearMap.ker (slopeMap (Finset.univ : Finset (Fin m)))

private def slopeTangent (I : Finset (Fin m)) : tangent m →ₗ[ℝ] ℝ :=
  (slopeMap I).comp (tangent m).subtype

private theorem slopeTangent_apply (I : Finset (Fin m)) (v : tangent m) :
    slopeTangent I v = slope v.val I :=
  slopeMap_apply I v.val

private def basisDiff (a b : Fin m) : tangent m := by
  classical
  refine ⟨fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0), ?_⟩
  unfold tangent
  rw [LinearMap.mem_ker]
  rw [slopeMap_apply]
  simp [slope, Finset.sum_sub_distrib]

private theorem slopeTangent_basisDiff (I : Finset (Fin m)) (a b : Fin m) :
    slopeTangent I (basisDiff a b) = (if a ∈ I then 1 else 0) - (if b ∈ I then 1 else 0) := by
  rw [slopeTangent_apply]
  simp [basisDiff, slope, Finset.sum_sub_distrib]

private theorem exists_missing {I : Finset (Fin m)} (h : I ≠ Finset.univ) :
    ∃ a, a ∉ I := by
  classical
  by_contra! H
  apply h
  ext a
  simp [H a]

private theorem slopeTangent_ne_zero {I : Finset (Fin m)} (hI : I ∈ properSubsets m) :
    slopeTangent I ≠ 0 := by
  obtain ⟨⟨a, ha⟩, hp⟩ := (mem_properSubsets _).mp hI
  obtain ⟨b, hb⟩ := exists_missing hp
  intro H
  have h := congrArg (fun L : tangent m →ₗ[ℝ] ℝ => L (basisDiff a b)) H
  simp [slopeTangent_basisDiff, ha, hb] at h

/-- Any nonempty proper slack has a transverse direction tangent to the slice. -/
theorem exists_transverse_direction {I : Finset (Fin m)} (hI : I ∈ properSubsets m) :
    ∃ v : Fin m → ℝ, (∑ i, v i) = 0 ∧ slope v I ≠ 0 := by
  obtain ⟨⟨a, ha⟩, hp⟩ := (mem_properSubsets _).mp hI
  obtain ⟨b, hb⟩ := exists_missing hp
  let v := basisDiff a b
  have hv := v.property
  unfold tangent at hv
  have hsum := LinearMap.mem_ker.mp hv
  rw [slopeMap_apply] at hsum
  refine ⟨v.val, hsum, ?_⟩
  rw [← slopeTangent_apply]
  simp [v, slopeTangent_basisDiff, ha, hb]

private def collision (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (I J : Finset (Fin m)) : tangent m →ₗ[ℝ] ℝ :=
  slack c y I • slopeTangent J - slack c y J • slopeTangent I

private theorem collision_ne_zero (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    {I J : Finset (Fin m)} (hI : I ∈ properSubsets m) (hJ : J ∈ properSubsets m) (hIJ : I ≠ J)
    (hIp : 0 < slack c y I) (hJp : 0 < slack c y J) : collision c y I J ≠ 0 := by
  classical
  have hd : ∃ a, (a ∈ I ∧ a ∉ J) ∨ (a ∈ J ∧ a ∉ I) := by
    by_contra! H
    apply hIJ
    ext a
    exact ⟨(H a).1, (H a).2⟩
  obtain ⟨a, ha | ha⟩ := hd
  · obtain ⟨b, hb⟩ := exists_missing ((mem_properSubsets _).mp hI).2
    intro H
    have h := congrArg (fun L : tangent m →ₗ[ℝ] ℝ => L (basisDiff a b)) H
    simp only [collision, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, slopeTangent_basisDiff] at h
    by_cases hbJ : b ∈ J <;> simp [ha.1, ha.2, hb, hbJ] at h <;> linarith only [h, hIp, hJp]
  · obtain ⟨b, hb⟩ := exists_missing ((mem_properSubsets _).mp hJ).2
    intro H
    have h := congrArg (fun L : tangent m →ₗ[ℝ] ℝ => L (basisDiff a b)) H
    simp only [collision, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, slopeTangent_basisDiff] at h
    by_cases hbI : b ∈ I <;> simp [ha.1, ha.2, hb, hbI] at h <;> linarith only [h, hIp, hJp]

/-- Through every interior point there is a slice-tangent affine line with
nonzero slopes and distinct intersections even for the nonplanar subset
slacks used in the return proof. -/
theorem exists_generic_direction (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hy : InInterior c y) :
    ∃ v : Fin m → ℝ, (∑ i, v i) = 0 ∧
      (∀ I ∈ properSubsets m, slope v I ≠ 0) ∧ Set.InjOn (root c y v) (properSubsets m) := by
  classical
  let S := properSubsets m
  let pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let maps := (S.image slopeTangent) ∪ (pairs.image (fun p => collision c y p.1 p.2))
  have hp := positiveSlacks c y hm hc hy
  have hmap (M : tangent m →ₗ[ℝ] ℝ) (hM : M ∈ maps) : M ≠ 0 := by
    rcases Finset.mem_union.mp hM with hM | hM
    · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hM
      exact slopeTangent_ne_zero hI
    · obtain ⟨⟨I, J⟩, hIJ, rfl⟩ := Finset.mem_image.mp hM
      obtain ⟨hpair, hne⟩ := Finset.mem_filter.mp hIJ
      obtain ⟨hI, hJ⟩ := Finset.mem_product.mp hpair
      obtain ⟨hIn, hIp⟩ := (mem_properSubsets _).mp hI
      obtain ⟨hJn, hJp⟩ := (mem_properSubsets _).mp hJ
      exact collision_ne_zero c y hI hJ hne (hp.2 I hIn hIp) (hp.2 J hJn hJp)
  obtain ⟨v, hv⟩ := finite_linear_avoidance maps hmap
  have hvker := v.property
  unfold tangent at hvker
  have hsum := LinearMap.mem_ker.mp hvker
  rw [slopeMap_apply] at hsum
  have hs (I : Finset (Fin m)) (hI : I ∈ S) : slope v.val I ≠ 0 := by
    rw [← slopeTangent_apply]
    exact hv _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨I, hI, rfl⟩))
  refine ⟨v.val, hsum, hs, ?_⟩
  intro I hI J hJ h
  by_contra hne
  have hIJ : (I, J) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI, hJ⟩, hne⟩
  have hcol := hv _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(I, J), hIJ, rfl⟩))
  apply hcol
  unfold root at h
  have hh := (div_eq_div_iff (hs I hI) (hs J hJ)).mp h
  simp only [collision, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, slopeTangent_apply]
  linarith only [hh]

/-- The generic direction satisfies every hypothesis needed to evaluate the
factorized residues at its facet intersections. -/
theorem exists_factorization_line (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hy : InInterior c y) :
    ∃ v : Fin m → ℝ, (∑ i, v i) = 0 ∧
      (∀ I ∈ facets m, slope v I ≠ 0) ∧ Set.InjOn (root c y v) (facets m) ∧
      ∀ I ∈ facets m, ∀ U, U.Nonempty → U ⊂ Finset.univ → U ≠ I →
        slack c (linePoint y v (root c y v I)) U ≠ 0 := by
  obtain ⟨v, hsum, hs, hr⟩ := exists_generic_direction hm c y hc hy
  refine ⟨v, hsum, fun I hI => hs I (facets_subset_properSubsets hI),
    fun I hI J hJ he => hr (facets_subset_properSubsets hI) (facets_subset_properSubsets hJ) he, ?_⟩
  intro I hI U hn hp hne
  have hU := (mem_properSubsets U).mpr ⟨hn, hp.ne⟩
  rw [← eval_factor_eq_slack c y v U (hs U hU), eval_factor]
  exact mul_ne_zero (hs U hU) (sub_ne_zero.mpr
    (fun he => hne (hr (facets_subset_properSubsets hI) hU he).symm))

end
end MarkovScattering.WordCanonicalUniqueness
