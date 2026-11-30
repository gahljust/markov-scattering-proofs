import MarkovScattering.WordCatalanFaces
import MarkovScattering.WordCatalanAmbient

open scoped BigOperators Pointwise

namespace MarkovScattering.WordPlanarTrees

open WordGeometry Module

variable {m : ℕ}

/-- Include the full-set constraint with the proper tube constraints. -/
def completedTubing (F : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  insert Finset.univ F

private theorem completed_nonempty_interval {F : Finset (Finset (Fin m))} (hF : IsTubing F)
    (hm : 0 < m) {J : Finset (Fin m)} (hJ : J ∈ completedTubing F) :
    J.Nonempty ∧ Interval J := by
  rcases Finset.mem_insert.mp hJ with h | h
  · rw [h]
    exact ⟨⟨⟨0,hm⟩,Finset.mem_univ _⟩, interval_univ m⟩
  · exact ⟨(hF.1 J h).1, (hF.1 J h).2.2⟩

/-- Each completed tube has a gap whose containing tubes are exactly its
supersets. -/
theorem exists_tube_representative {F : Finset (Finset (Fin m))} (hF : IsTubing F) (hm : 0 < m)
    {J : Finset (Fin m)} (hJ : J ∈ completedTubing F) :
    ∃ a ∈ J, ∀ I ∈ completedTubing F, a ∈ I ↔ J ⊆ I := by
  obtain ⟨hn,hi⟩ := completed_nonempty_interval hF hm hJ
  let G := (completedTubing F).filter (· ⊂ J)
  obtain ⟨a,ha,hAvoid⟩ := exists_gap_outside_proper_tubes hi hn G
    (fun I hI => ⟨(completed_nonempty_interval hF hm (Finset.mem_filter.mp hI).1).1,
      (Finset.mem_filter.mp hI).2⟩)
    (fun A hA B hB => completed_compatible hF A (Finset.mem_filter.mp hA).1 B
      (Finset.mem_filter.mp hB).1)
  refine ⟨a,ha,fun I hI => ⟨?_,fun h => h ha⟩⟩
  intro haI
  rcases completed_compatible hF J hJ I hI with h | h | h
  · exact h
  · by_cases he : I = J
    · exact he.symm ▸ Finset.Subset.refl _
    · have hProper := Finset.ssubset_iff_subset_ne.mpr ⟨h,he⟩
      exact (hAvoid I (Finset.mem_filter.mpr ⟨hI,hProper⟩) haI).elim
  · exact (Finset.disjoint_left.mp h.1 ha haI).elim

private theorem exists_parent_tube {F : Finset (Finset (Fin m))} (hF : IsTubing F) (hm : 0 < m)
    {J : Finset (Fin m)} (hJ : J ∈ completedTubing F) (hProper : J ≠ Finset.univ) :
    ∃ P ∈ completedTubing F, J ⊂ P ∧
      ∀ K ∈ completedTubing F, J ⊂ K → P ⊆ K := by
  let G := (completedTubing F).filter (J ⊂ ·)
  have hn : G.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self .., Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hProper⟩⟩⟩
  obtain ⟨P,hP,hMin⟩ := G.exists_min_image Finset.card hn
  obtain ⟨hPg,hJP⟩ := Finset.mem_filter.mp hP
  refine ⟨P,hPg,hJP,?_⟩
  intro K hK hJK
  rcases completed_compatible hF P hPg K hK with h | h | h
  · exact h
  · by_cases he : K = P
    · exact he.symm ▸ Finset.Subset.refl _
    · have hStrict := Finset.ssubset_iff_subset_ne.mpr ⟨h,he⟩
      exact ((not_lt_of_ge (hMin K (Finset.mem_filter.mpr ⟨hK,hJK⟩)))
        (Finset.card_lt_card hStrict)).elim
  · obtain ⟨a,ha⟩ := (completed_nonempty_interval hF hm hJ).1
    exact (Finset.disjoint_left.mp h.1 (hJP.1 ha) (hJK.1 ha)).elim

private def tubeSum (J : Finset (Fin m)) : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ J, LinearMap.proj i

@[simp] private theorem tubeSum_apply (J : Finset (Fin m)) (y : Fin m → ℝ) :
    tubeSum J y = ∑ i ∈ J, y i := by simp [tubeSum]

private theorem tubeSum_single (J : Finset (Fin m)) (a : Fin m) :
    tubeSum J (Pi.single a (1 : ℝ)) = if a ∈ J then 1 else 0 := by
  simp [Pi.single_apply]

/-- The linear map collecting the sums on a tubing and on the full set. -/
def tubeSums (F : Finset (Finset (Fin m))) :
    (Fin m → ℝ) →ₗ[ℝ] (completedTubing F → ℝ) :=
  LinearMap.pi fun I => tubeSum I.val

@[simp] theorem tubeSums_apply (F : Finset (Finset (Fin m))) (y : Fin m → ℝ)
    (J : completedTubing F) : tubeSums F y J = ∑ i ∈ J.val, y i := tubeSum_apply _ _

private theorem tubeSums_preimage_single {F : Finset (Finset (Fin m))} (hF : IsTubing F)
    (hm : 0 < m) (J : completedTubing F) :
    ∃ v : Fin m → ℝ, tubeSums F v = Pi.single J 1 := by
  classical
  obtain ⟨a,ha,hA⟩ := exists_tube_representative hF hm J.property
  by_cases hFull : J.val = Finset.univ
  · refine ⟨Pi.single a 1, ?_⟩
    funext K
    change tubeSum K.val (Pi.single a (1 : ℝ)) = (Pi.single J (1 : ℝ) : completedTubing F → ℝ) K
    rw [tubeSum_single]
    simp only [hA K.val K.property]
    by_cases he : K = J
    · subst K
      simp
    · have hNo : ¬ J.val ⊆ K.val := fun h => he (Subtype.ext
        (Finset.Subset.antisymm (hFull.symm ▸ Finset.subset_univ _) h))
      simp [hNo,he]
  · obtain ⟨P,hP,hJP,hMin⟩ := exists_parent_tube hF hm J.property hFull
    obtain ⟨b,hb,hB⟩ := exists_tube_representative hF hm hP
    refine ⟨Pi.single a 1 - Pi.single b 1, ?_⟩
    funext K
    change tubeSum K.val (Pi.single a (1 : ℝ) - Pi.single b 1) = (Pi.single J (1 : ℝ) : completedTubing F → ℝ) K
    rw [map_sub, tubeSum_single, tubeSum_single]
    simp only [hA K.val K.property, hB K.val K.property]
    by_cases he : K = J
    · subst K
      have hNo : ¬ P ⊆ J.val := hJP.2
      simp [hNo]
    · by_cases hSub : J.val ⊆ K.val
      · have hStrict : J.val ⊂ K.val := Finset.ssubset_iff_subset_ne.mpr
          ⟨hSub,fun h => he (Subtype.ext h.symm)⟩
        have hParent := hMin K.val K.property hStrict
        simp [hSub,hParent,he]
      · have hNo : ¬ P ⊆ K.val := fun h => hSub (hJP.1.trans h)
        simp [hSub,hNo,he]

/-- The completed tube-sum equations are independent. A representative gap
of each tube, minus that of its parent, maps to the corresponding unit vector. -/
theorem tubeSums_surjective {F : Finset (Finset (Fin m))} (hF : IsTubing F) (hm : 0 < m) :
    Function.Surjective (tubeSums F) := by
  classical
  choose V hV using tubeSums_preimage_single hF hm
  intro r
  refine ⟨∑ J, r J • V J,?_⟩
  rw [map_sum]
  simp_rw [map_smul,hV]
  funext K
  simp [Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, Finset.sum_ite_eq]

private theorem tubeSums_eq_of_face (c : Finset (Fin m) → ℝ)
    {F : Finset (Finset (Fin m))} {x y : Fin m → ℝ}
    (hx : x ∈ tubingFace c F) (hy : y ∈ tubingFace c F) :
    tubeSums F x = tubeSums F y := by
  funext J
  rw [tubeSums_apply, tubeSums_apply]
  rcases Finset.mem_insert.mp J.property with h | h
  · rw [h, ((mem_slice _ _).mp hx.1.1), ((mem_slice _ _).mp hy.1.1)]
  · have hEq := (hx.2 J.val h).trans (hy.2 J.val h).symm
    unfold slack at hEq
    linarith only [hEq]

private theorem tubeSums_eq_of_ker (F : Finset (Finset (Fin m))) {v : Fin m → ℝ}
    (hv : v ∈ LinearMap.ker (tubeSums F)) (y : Fin m → ℝ) (t : ℝ) :
    tubeSums F (t • v + y) = tubeSums F y := by
  rw [map_add, map_smul, LinearMap.mem_ker.mp hv, smul_zero, zero_add]

private theorem slack_smul_add (c : Finset (Fin m) → ℝ) (v y : Fin m → ℝ) (t : ℝ)
    (I : Finset (Fin m)) :
    slack c (t • v + y) I = slack c y I + t * ∑ i ∈ I, v i := by
  simp only [slack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Every direction satisfying the homogeneous tube equations occurs as a
scaled difference of feasible points of the face, by a small move from the
point with exactly the intended tight intervals. -/
theorem vectorSpan_tubingFace_eq_ker (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) :
    vectorSpan ℝ (tubingFace c F) = LinearMap.ker (tubeSums F) := by
  classical
  apply le_antisymm
  · rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_vsub.mp hv
    apply LinearMap.mem_ker.mpr
    change tubeSums F (x - y) = 0
    rw [map_sub, tubeSums_eq_of_face c hx hy, sub_self]
  · intro v hv
    let p := tubingPoint c F
    have hp : p ∈ tubingFace c F := tubingPoint_mem_face c hc hF
    let families := (Finset.univ : Finset (Fin m)).powerset.filter fun I =>
      I.Nonempty ∧ I ≠ Finset.univ ∧ Interval I ∧ I ∉ F
    let vals := insert (1 : ℝ) (families.image (slack c p))
    have hVals : vals.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
    let d := vals.min' hVals
    have hd : 0 < d := by
      change 0 < vals.min' hVals
      rcases Finset.mem_insert.mp (vals.min'_mem hVals) with h | h
      · exact h.symm ▸ zero_lt_one
      · obtain ⟨I,hI,hEq⟩ := Finset.mem_image.mp h
        obtain ⟨hn,hp',hi,hIF⟩ := (Finset.mem_filter.mp hI).2
        exact hEq ▸ tubingPoint_slack_other c hc hF hn hp' hi hIF
    let B : ℝ := ∑ i, |v i|
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let t := d / (2 * (1+B))
    have hDen : 0 < 1+B := by linarith
    have ht : 0 < t := div_pos hd (mul_pos zero_lt_two hDen)
    have hTD : t * (1+B) = d / 2 := by
      dsimp [t]
      field_simp [ne_of_gt hDen]
    let q := t • v + p
    have hQsum (I : completedTubing F) : (∑ i ∈ I.val, q i) = ∑ i ∈ I.val, p i := by
      simpa only [tubeSums_apply] using congrFun (tubeSums_eq_of_ker F hv p t) I
    have hTight (I : Finset (Fin m)) (hI : I ∈ F) : slack c q I = 0 := by
      rw [slack, hQsum ⟨I,Finset.mem_insert_of_mem hI⟩]
      exact hp.2 I hI
    have hQ : q ∈ tubingFace c F := by
      refine ⟨⟨(mem_slice _ _).mpr ((hQsum ⟨Finset.univ,Finset.mem_insert_self ..⟩).trans
        ((mem_slice _ _).mp hp.1.1)), ?_⟩, hTight⟩
      intro I hn hp' hI
      by_cases hIF : I ∈ F
      · rw [hTight I hIF]
      · have hFam : I ∈ families :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hn,hp',hI,hIF⟩
        have hDle : d ≤ slack c p I :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hFam))
        have hAbs : -B ≤ ∑ i ∈ I, v i := by
          calc
            _ ≤ -(∑ i ∈ I, |v i|) := neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun i _ _ => abs_nonneg _))
            _ = ∑ i ∈ I, -|v i| := (Finset.sum_neg_distrib (s := I) (fun i => |v i|)).symm
            _ ≤ _ := Finset.sum_le_sum fun _ _ => neg_abs_le _
        have hScaled := mul_le_mul_of_nonneg_left hAbs ht.le
        change 0 ≤ slack c (t • v + p) I
        rw [slack_smul_add]
        nlinarith only [hDle, hTD, hd, ht, hScaled]
    have hDiff := vsub_mem_vectorSpan ℝ hQ hp
    have hV : t⁻¹ • (q -ᵥ p) = v := by
      change t⁻¹ • ((t • v + p) - p) = v
      rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
    exact hV ▸ (vectorSpan ℝ (tubingFace c F)).smul_mem (t⁻¹) hDiff

/-- The affine codimension of a tubing face within the slice equals the
number of its proper tubes. -/
theorem tubingFace_finrank_add_card (c : Finset (Fin m) → ℝ) (hm : 0 < m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) :
    finrank ℝ (vectorSpan ℝ (tubingFace c F)) + F.card = m - 1 := by
  rw [vectorSpan_tubingFace_eq_ker c hc hF]
  have hNot : (Finset.univ : Finset (Fin m)) ∉ F :=
    fun h => (hF.1 _ h).2.1 rfl
  have hCard : (completedTubing F).card = F.card + 1 :=
    Finset.card_insert_of_notMem hNot
  have h := (tubeSums F).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tubeSums_surjective hF hm), finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe,hCard,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  omega

theorem tubingFace_finrank (c : Finset (Fin m) → ℝ) (hm : 0 < m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) :
    finrank ℝ (vectorSpan ℝ (tubingFace c F)) = m - 1 - F.card := by
  have h := tubingFace_finrank_add_card c hm hc hF
  omega

end MarkovScattering.WordPlanarTrees

namespace MarkovScattering.WordGeometry

open Module WordPlanarTrees

variable {m : ℕ}

/-- The positive interval region spans the whole adjacent-coordinate hyperplane. -/
theorem kinematicRegion_finrank (c : Finset (Fin m) → ℝ) (hm : 0 < m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    finrank ℝ (vectorSpan ℝ (kinematicRegion c)) = m - 1 := by
  have h : IsTubing (∅ : Finset (Finset (Fin m))) := by simp [IsTubing]
  have hFace : tubingFace c ∅ = kinematicRegion c := by
    ext y
    simp [tubingFace]
  have hRank := tubingFace_finrank c hm hc (F := ∅) h
  rw [hFace,Finset.card_empty,Nat.sub_zero] at hRank
  exact hRank

/-- Each corresponding transition-matrix face retains its affine dimension. -/
theorem image_tubingFace_finrank (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Finset (Finset (Fin m))} (hF : IsTubing F) :
    finrank ℝ (vectorSpan ℝ (affineKernel c '' tubingFace c F)) = m - 1 - F.card := by
  rw [← (affineKernel c).vectorSpan_image_eq_submodule_map]
  have hInj := ((affineKernel c).linear_injective_iff).mpr
    (affineKernel_injective c hm (scale_pos c hm hc))
  exact (Submodule.equivMapOfInjective (affineKernel c).linear hInj _).finrank_eq.symm.trans
    (tubingFace_finrank c (by omega) hc hF)

end MarkovScattering.WordGeometry
