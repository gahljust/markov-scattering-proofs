import MarkovScattering.WordCanonicalUniquenessSlice

/-! # Independent factorization data determine the word amplitude on a transverse line -/

namespace MarkovScattering.WordCanonicalUniqueness

open Polynomial WordGeometry WordPlanarTrees WordResidue Filter
open scoped BigOperators Topology

noncomputable section

variable {m : ℕ}

theorem continuous_slack_on_line (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (I : Finset (Fin m)) : Continuous (fun t => slack c (linePoint y v t) I) := by
  unfold slack linePoint
  exact (continuous_finset_sum I fun i _ => continuous_const.add
    (continuous_id.mul continuous_const)).sub continuous_const

/-- The product of the two lower-channel word amplitudes at the intersection. -/
def factorizedResidue (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (I : Finset (Fin m)) : ℝ :=
  let D := slack c (linePoint y v (root c y v I))
  MarkovScattering.rootOrderSum D I *
    MarkovScattering.rootOrderSum (contractedSlack D I) (Finset.univ \ I)

/-- The polynomial residue is identified with independent lower-factor data
by the actual planar channel limit. -/
theorem treeLine_residue_factorizes (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (hs : ∀ I ∈ facets m, slope v I ≠ 0) (hr : Set.InjOn (root c y v) (facets m))
    {I : Finset (Fin m)} (hI : I ∈ facets m)
    (hregular : ∀ U, U.Nonempty → U ⊂ Finset.univ → U ≠ I →
      slack c (linePoint y v (root c y v I)) U ≠ 0) :
    residue (facets m) (slope v) (root c y v) (treeNumerator c y v) I =
      factorizedResidue c y v I := by
  classical
  let a := root c y v I
  let f := 𝓝[≠] a
  haveI : NeBot f := inferInstanceAs (NeBot (𝓝[≠] a))
  have hf : Tendsto (fun x : ℝ => x) f (𝓝 a) := nhdsWithin_le_nhds
  have hne : ∀ᶠ x in f, x ≠ a := self_mem_nhdsWithin
  let D (x : ℝ) := slack c (linePoint y v x)
  have hD (U : Finset (Fin m)) : Tendsto (fun x => D x U) f (𝓝 (D a U)) :=
    (continuous_slack_on_line c y v U).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : D a I = 0 := by
    change slack c (linePoint y v a) I = 0
    rw [← eval_factor_eq_slack c y v I (hs I hI), eval_factor]
    change slope v I * (a - a) = 0
    ring
  have hevI : ∀ᶠ x in f, D x I ≠ 0 := by
    filter_upwards [hne] with x hx
    change slack c (linePoint y v x) I ≠ 0
    rw [← eval_factor_eq_slack c y v I (hs I hI), eval_factor]
    exact mul_ne_zero (hs I hI) (sub_ne_zero.mpr hx)
  let S : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun U => U.Nonempty ∧ U ⊂ Finset.univ ∧ U ≠ I)
  have hevS : ∀ᶠ x in f, ∀ U ∈ S, D x U ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro U hU
    obtain ⟨hn, hp, he⟩ := (Finset.mem_filter.mp hU).2
    exact (hD U).eventually_ne (hregular U hn hp he)
  have hev : ∀ᶠ x in f, ∀ U, U ⊂ Finset.univ → U.Nonempty → D x U ≠ 0 := by
    filter_upwards [hevI, hevS] with x hxI hxS U hp hn
    by_cases he : U = I
    · simpa only [he] using hxI
    · exact hxS U (by simp [S, hn, hp, he])
  obtain ⟨hIn, hIp, _⟩ := (mem_facets I).mp hI
  have hp : I ⊂ (Finset.univ : Finset (Fin m)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hIp⟩
  have hphysical := tendsto_channel_mul_amplitude (f := f) D (D a)
    (interval_univ m) hIn hp hD hzero hregular
    (hev.mono (fun x hx => ⟨slack_additive c (linePoint y v x), hx⟩))
  have hcandidate := tendsto_slack_mul_candidate hs hr hI (treeNumerator c y v) hf hne
  apply tendsto_nhds_unique hcandidate
  apply hphysical.congr'
  filter_upwards [hev] with x hx
  have hoff (J : Finset (Fin m)) (hJ : J ∈ facets m) : x ≠ root c y v J := by
    obtain ⟨hJn, hJp, _⟩ := (mem_facets J).mp hJ
    have hd := hx J (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hJp⟩) hJn
    intro he
    apply hd
    change slack c (linePoint y v x) J = 0
    rw [← eval_factor_eq_slack c y v J (hs J hJ), eval_factor, he, sub_self, mul_zero]
  rw [treeNumerator_candidate_eq c y v hs hoff, eval_factor_eq_slack c y v I (hs I hI)]

/-- Independent lower-factor data and the strict degree bound uniquely
characterize admissible rational candidates on the stated generic line. -/
theorem unique_line_from_factorized_residues (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (hs : ∀ I ∈ facets m, slope v I ≠ 0) (hr : Set.InjOn (root c y v) (facets m))
    (hregular : ∀ I ∈ facets m, ∀ U, U.Nonempty → U ⊂ Finset.univ → U ≠ I →
      slack c (linePoint y v (root c y v I)) U ≠ 0)
    (p : Polynomial ℝ) (hp : p.natDegree < (facets m).card)
    (hres : ∀ I ∈ facets m,
      residue (facets m) (slope v) (root c y v) p I = factorizedResidue c y v I) :
    p = treeNumerator c y v := by
  apply unique_tree_candidate hm c y v hs hr p hp
  intro I hI
  exact (hres I hI).trans (treeLine_residue_factorizes c y v hs hr hI (hregular I hI)).symm

end
end MarkovScattering.WordCanonicalUniqueness
