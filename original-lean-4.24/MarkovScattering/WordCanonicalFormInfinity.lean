import MarkovScattering.WordCanonicalFormAmbient

/-! # Cancellation of the leading homogeneous term -/

namespace MarkovScattering.WordCanonicalForm

open WordGeometry WordPlanarTrees WordCanonicalUniqueness Polynomial Filter
open scoped BigOperators Topology

noncomputable section

variable {m : ℕ}

private theorem reciprocal_product_erase {V : Type*} [DecidableEq V]
    (x : V → ℝ) (S : Finset V) {a : V} (ha : a ∈ S)
    (hx : ∀ b ∈ S, x b ≠ 0) :
    (∏ b ∈ S.erase a, x b)⁻¹ = x a / (∏ b ∈ S, x b) := by
  rw [← Finset.mul_prod_erase S x ha, div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
    mul_comm (x a), mul_assoc, mul_inv_cancel₀ (hx a ha), mul_one]

/-- With fully additive denominators, the sum over all prefixes factorizes
into the independent singleton propagators. -/
theorem orderSum_additive_sums {V : Type*} [DecidableEq V]
    (x : V → ℝ) (S : Finset V)
    (hn : ∀ T ⊆ S, T.Nonempty → ∑ i ∈ T, x i ≠ 0) :
    orderSum (fun T => ∑ i ∈ T, x i) S = (∏ i ∈ S, x i)⁻¹ := by
  by_cases hS : S.Nonempty
  · have hx : ∀ a ∈ S, x a ≠ 0 := by
      intro a ha
      simpa using hn {a} (Finset.singleton_subset_iff.mpr ha) (by simp)
    rw [orderSum_delete _ _ hS]
    have he : ∀ a ∈ S, orderSum (fun T => ∑ i ∈ T, x i) (S.erase a) =
        x a / (∏ b ∈ S, x b) := by
      intro a ha
      rw [orderSum_additive_sums x (S.erase a)
        (fun T hT => hn T (hT.trans (Finset.erase_subset _ _)))]
      exact reciprocal_product_erase x S ha hx
    rw [Finset.sum_congr rfl he]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [mul_right_comm, mul_inv_cancel₀ (hn S (Finset.Subset.refl S) hS), one_mul]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    simp
termination_by S.card
decreasing_by
  exact Finset.card_lt_card (Finset.erase_ssubset ha)

/-- On the homogeneous sum-zero slice, the leading coefficient cancels even
though each individual planar diagram has homogeneous degree one less than
the number of gaps. -/
theorem amplitude_homogeneous_zero (v : Fin m → ℝ) (hm : 2 ≤ m)
    (hSum : ∑ i, v i = 0)
    (hn : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, v i ≠ 0) :
    amplitude (fun S => ∑ i ∈ S, v i) Finset.univ = 0 := by
  classical
  let D : Finset (Fin m) → ℝ := fun S => ∑ i ∈ S, v i
  have hAdd : AdditiveOn (lineGraph m) D Finset.univ := by
    intro U W hU hSep
    exact Finset.sum_union hSep.1
  have hPart : ∀ T : Finset (Fin m), T ⊂ Finset.univ → T.Nonempty → D T ≠ 0 :=
    fun T hT hTn => hn T hTn hT.ne
  rw [← rootOrderSum_eq_amplitude D _ (interval_univ m) hAdd hPart,
    rootOrderSum_delete _ _ (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))]
  have hx : ∀ a ∈ (Finset.univ : Finset (Fin m)), v a ≠ 0 := by
    intro a ha
    have hSingleton : ({a} : Finset (Fin m)) ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      simp at hc
      omega
    simpa using hn {a} (by simp) hSingleton
  have he : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      orderSum D (Finset.univ.erase a) = v a / (∏ b, v b) := by
    intro a ha
    have hProper := Finset.erase_ssubset ha
    rw [orderSum_additive_sums v (Finset.univ.erase a)
      (fun T hT hTn => hPart T (Finset.ssubset_of_subset_of_ssubset hT hProper) hTn)]
    exact reciprocal_product_erase v Finset.univ ha hx
  rw [Finset.sum_congr rfl he]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, hSum, zero_mul]

/-- All actual planar terms have exactly the same scaling degree. -/
theorem amplitude_scale (D : Finset (Fin m) → ℝ) (t : ℝ) :
    amplitude (fun I => t * D I) Finset.univ =
      t⁻¹ ^ (m - 1) * amplitude D Finset.univ := by
  unfold amplitude
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hT' := (mem_trees _ _).mp hT
  have hCard : T.channels.toFinset.card = m - 1 := by
    rw [List.toFinset_card_of_nodup (channels_nodup hT'), Tree.channels_length, hT'.junctions]
    simp
  rw [diagramWeight_eq_prod, diagramWeight_eq_prod,
    ← List.prod_toFinset _ (channels_nodup hT'), ← List.prod_toFinset _ (channels_nodup hT')]
  simp_rw [mul_inv_rev, mul_comm _ (t⁻¹)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hCard]

def homogenizedSlack (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (I : Finset (Fin m)) : Polynomial ℝ :=
  C (slope v I) + X * C (slack c y I)

def homogenizedNumerator (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ) : Polynomial ℝ :=
  ∑ T ∈ trees (Finset.univ : Finset (Fin m)),
    ∏ I ∈ facets m \ T.channels.toFinset, homogenizedSlack c y v I

private theorem eval_homogenizedSlack (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (t : ℝ) (I : Finset (Fin m)) :
    (homogenizedSlack c y v I).eval t = slack (t • c) (v + t • y) I := by
  simp [homogenizedSlack, slack, slope, Finset.sum_add_distrib, Finset.mul_sum, mul_sub,
    eval_finset_sum]
  simp only [mul_comm t, add_sub_assoc]

private theorem eval_homogenizedNumerator (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (t : ℝ) :
    (homogenizedNumerator c y v).eval t =
      MvPolynomial.eval (v + t • y) (canonicalNumerator (t • c)) := by
  simp only [homogenizedNumerator, canonicalNumerator, eval_finset_sum, eval_prod,
    map_sum, map_prod, eval_polynomialSlack, eval_homogenizedSlack]

private theorem homogenizedSlack_radial_eval (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    {t : ℝ} (ht : t ≠ 0) (I : Finset (Fin m)) :
    (homogenizedSlack c y v I).eval t = t * slack c (linePoint y v t⁻¹) I := by
  have hv : v + t • y = t • linePoint y v t⁻¹ := by
    funext i
    change v i + t * y i = t * (y i + t⁻¹ * v i)
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht, one_mul, add_comm]
  rw [eval_homogenizedSlack, hv]
  simp [slack, Finset.mul_sum, mul_sub]

/-- The homogeneous leading coefficient of the denominator-cleared numerator
vanishes on every generic tangent direction of the affine slice. -/
theorem homogenizedNumerator_eval_zero (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (y v : Fin m → ℝ) (hv : ∑ i, v i = 0)
    (hn : ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → slope v I ≠ 0) :
    (homogenizedNumerator c y v).eval 0 = 0 := by
  have hFacets : ∀ I ∈ facets m, slack ((0 : ℝ) • c) (v + (0 : ℝ) • y) I ≠ 0 := by
    intro I hI
    obtain ⟨hIn, hIp, _⟩ := (mem_facets I).mp hI
    simpa [slack, slope] using hn I hIn hIp
  have h := canonicalNumerator_realizes_amplitude ((0 : ℝ) • c) (v + (0 : ℝ) • y) hFacets
  have he : slack ((0 : ℝ) • c) (v + (0 : ℝ) • y) = fun I => slope v I := by
    funext I
    simp [slack, slope]
  unfold multivariateCandidate at h
  rw [show amplitude (slack ((0 : ℝ) • c) (v + (0 : ℝ) • y)) Finset.univ = 0 by
    rw [he]; exact amplitude_homogeneous_zero v hm hv hn, div_eq_zero_iff] at h
  rcases h with (h | h)
  · rw [eval_homogenizedNumerator]
    exact h
  · exact (Finset.prod_ne_zero_iff.mpr hFacets h).elim

/-- Dividing out the vanishing projective parameter gives a rational
extension along a generic transverse curve to the hyperplane at infinity. -/
def radialExtension (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ) (t : ℝ) : ℝ :=
  (homogenizedNumerator c y v).divX.eval t /
    ∏ I ∈ facets m, (homogenizedSlack c y v I).eval t

theorem radialExtension_eq_amplitude (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (y v : Fin m → ℝ) (hv : ∑ i, v i = 0)
    (hn : ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → slope v I ≠ 0)
    {t : ℝ} (ht : t ≠ 0)
    (hRegular : ∀ I ∈ facets m, (homogenizedSlack c y v I).eval t ≠ 0) :
    amplitude (slack c (linePoint y v t⁻¹)) Finset.univ / t ^ m =
      radialExtension c y v t := by
  have hRegular' : ∀ I ∈ facets m, slack (t • c) (v + t • y) I ≠ 0 := by
    intro I hI
    simpa only [eval_homogenizedSlack] using hRegular I hI
  have h := canonicalNumerator_realizes_amplitude (t • c) (v + t • y) hRegular'
  have he : slack (t • c) (v + t • y) = fun I => t * slack c (linePoint y v t⁻¹) I := by
    funext I
    rw [← eval_homogenizedSlack, homogenizedSlack_radial_eval c y v ht]
  unfold multivariateCandidate at h
  rw [← eval_homogenizedNumerator] at h
  simp_rw [← eval_homogenizedSlack] at h
  rw [he, amplitude_scale] at h
  have hz : (homogenizedNumerator c y v).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, homogenizedNumerator_eval_zero hm c y v hv hn]
  have hd := X_mul_divX_add (homogenizedNumerator c y v)
  rw [hz, C_0, add_zero] at hd
  have hed := congrArg (Polynomial.eval t) hd
  simp only [eval_mul, eval_X] at hed
  rw [← hed, ← mul_div_assoc'] at h
  unfold radialExtension
  calc
    _ = (t⁻¹ ^ (m - 1) * amplitude (slack c (linePoint y v t⁻¹)) Finset.univ) / t := by
      rw [inv_pow, inv_mul_eq_div, div_div, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    _ = _ := by rw [← h, mul_comm t, mul_div_cancel_right₀ _ ht]

private theorem divX_X_mul (p : Polynomial ℝ) : (X * p).divX = p := by
  ext n
  rw [coeff_divX, coeff_X_mul]

private theorem continuous_homogenizedSlack (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (I : Finset (Fin m)) :
    Continuous (fun q : (Fin m → ℝ) × ℝ => (homogenizedSlack c y q.1 I).eval q.2) := by
  simp only [homogenizedSlack, eval_add, eval_C, eval_mul, eval_X, slope]
  exact (continuous_finset_sum _ (fun i _ => (continuous_apply i).comp continuous_fst)).add
    (continuous_snd.mul continuous_const)

private theorem continuous_eval_divX_prod (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (S : Finset (Finset (Fin m))) :
    Continuous (fun q : (Fin m → ℝ) × ℝ =>
      (∏ I ∈ S, homogenizedSlack c y q.1 I).divX.eval q.2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert I S hIS ih =>
    simp only [Finset.prod_insert hIS]
    simp only [homogenizedSlack, add_mul, divX_add, divX_C_mul, mul_assoc, divX_X_mul,
      eval_add, eval_mul, eval_C]
    have hS : Continuous (fun q : (Fin m → ℝ) × ℝ =>
        (∏ I ∈ S, homogenizedSlack c y q.1 I).eval q.2) := by
      simp only [eval_prod]
      exact continuous_finset_prod _ (fun J _ => continuous_homogenizedSlack c y J)
    have hSlope : Continuous (fun q : (Fin m → ℝ) × ℝ => slope q.1 I) :=
      continuous_finset_sum _ (fun i _ => (continuous_apply i).comp continuous_fst)
    exact (hSlope.mul ih).add (continuous_const.mul hS)

/-- The extension is jointly continuous in the direction and reciprocal
radial variable wherever the homogenized facet factors stay nonzero. -/
theorem radialExtension_continuousAt (c : Finset (Fin m) → ℝ) (y v : Fin m → ℝ)
    (t : ℝ) (h : ∀ I ∈ facets m, (homogenizedSlack c y v I).eval t ≠ 0) :
    ContinuousAt (fun q : (Fin m → ℝ) × ℝ => radialExtension c y q.1 q.2) (v, t) := by
  have hNum : Continuous (fun q : (Fin m → ℝ) × ℝ =>
      (homogenizedNumerator c y q.1).divX.eval q.2) := by
    change Continuous (fun q : (Fin m → ℝ) × ℝ =>
      (divX_hom (∑ T ∈ trees (Finset.univ : Finset (Fin m)),
        ∏ I ∈ facets m \ T.channels.toFinset, homogenizedSlack c y q.1 I)).eval q.2)
    simp only [map_sum, eval_finset_sum, divX_hom_toFun]
    exact continuous_finset_sum _ (fun T _ => continuous_eval_divX_prod c y _)
  have hDen := continuous_finset_prod (facets m)
    (fun I _ => continuous_homogenizedSlack c y I)
  exact hNum.continuousAt.div hDen.continuousAt (Finset.prod_ne_zero_iff.mpr h)

/-- At any generic tangent direction, the potentially singular projective
coefficient has a finite limit after the exact cancellation. -/
theorem amplitude_projective_coefficient_tendsto (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (y v : Fin m → ℝ) (hv : ∑ i, v i = 0)
    (hn : ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → slope v I ≠ 0) :
    Tendsto (fun t : ℝ => amplitude (slack c (linePoint y v t⁻¹)) Finset.univ / t ^ m)
      (𝓝[≠] (0 : ℝ)) (𝓝 (radialExtension c y v 0)) := by
  let f := 𝓝[≠] (0 : ℝ)
  have hFacets (I : Finset (Fin m)) (hI : I ∈ facets m) :
      (homogenizedSlack c y v I).eval 0 ≠ 0 := by
    obtain ⟨hIn, hIp, _⟩ := (mem_facets I).mp hI
    simpa [homogenizedSlack] using hn I hIn hIp
  have hx (I : Finset (Fin m)) :
      Tendsto (fun t => (homogenizedSlack c y v I).eval t) f (𝓝 ((homogenizedSlack c y v I).eval 0)) :=
    (homogenizedSlack c y v I).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFull : ∀ᶠ t in f, ∀ I ∈ facets m, (homogenizedSlack c y v I).eval t ≠ 0 := by
    rw [Filter.eventually_all_finset]
    exact fun I hI => (hx I).eventually_ne (hFacets I hI)
  have hN : Tendsto (fun t => (homogenizedNumerator c y v).divX.eval t) f
      (𝓝 ((homogenizedNumerator c y v).divX.eval 0)) :=
    (homogenizedNumerator c y v).divX.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := hN.div (tendsto_finset_prod _ (fun I _ => hx I)) (Finset.prod_ne_zero_iff.mpr hFacets)
  apply h.congr'
  filter_upwards [hFull, (self_mem_nhdsWithin : ∀ᶠ t in f, t ≠ 0)] with t ht htn
  exact (radialExtension_eq_amplitude hm c y v hv hn htn ht).symm

end
end MarkovScattering.WordCanonicalForm
