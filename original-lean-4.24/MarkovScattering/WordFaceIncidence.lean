import MarkovScattering.WordAffineSlice
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace MarkovScattering.WordGeometry

open WordChain

variable {m : ℕ}

/-- The positive-slice region as a subset of the adjacent coordinates. -/
def kinematicRegion (c : Finset (Fin m) → ℝ) : Set (Fin m → ℝ) :=
  {y | y ∈ slice c ∧ InRegion c y}

/-- The face that retains every binding proper interval inequality at a point. -/
def activeFace (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {z ∈ kinematicRegion c | ∀ J, J.Nonempty → J ≠ Finset.univ → Interval J →
    slack c y J = 0 → slack c z J = 0}

/-- The stochastic matrices whose support lies within the support of the anchor. -/
def supportFace (P : State m → State m → ℝ) : Set (State m → State m → ℝ) :=
  {Q ∈ stochasticRegion m | ∀ w v, P w v = 0 → Q w v = 0}

private noncomputable def properIntervals (m : ℕ) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.powerset.filter fun I => I.Nonempty ∧ I ≠ Finset.univ ∧ Interval I

private theorem mem_properIntervals (I : Finset (Fin m)) :
    I ∈ properIntervals m ↔ I.Nonempty ∧ I ≠ Finset.univ ∧ Interval I := by
  classical
  simp [properIntervals]

private theorem slack_combo (c : Finset (Fin m) → ℝ) (a b : ℝ) (hab : a + b = 1)
    (y z : Fin m → ℝ) (J : Finset (Fin m)) :
    slack c (a • y + b • z) J = a * slack c y J + b * slack c z J := by
  unfold slack
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linear_combination (∑ I ∈ intervalTerms J, c I) * hab

private theorem zero_left_of_combo {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : a * u + b * v = 0) : u = 0 := by
  by_contra! hNe
  have hu' := mul_pos ha (lt_of_le_of_ne hu (Ne.symm hNe))
  have hv' := mul_nonneg hb hv
  linarith

/-- Binding interval inequalities define an extreme subset of the kinematic region. -/
theorem activeFace_isExtreme (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ) :
    IsExtreme ℝ (kinematicRegion c) (activeFace c y) := by
  refine ⟨fun z hz => hz.1, ?_⟩
  intro x hx w hw z hz hSeg
  refine ⟨hx, ?_⟩
  intro J hn hp hi hy
  rw [openSegment_eq_image] at hSeg
  obtain ⟨t, ht, rfl⟩ := hSeg
  have hEq := hz.2 J hn hp hi hy
  rw [slack_combo c (1 - t) t (by ring)] at hEq
  exact zero_left_of_combo (sub_pos.mpr ht.2) ht.1.le
    (hx.2 J hn hp hi) (hw.2 J hn hp hi) hEq

/-- Each point on the active face is an endpoint of an open segment through
the anchor point, with its other endpoint in the same region. -/
theorem anchor_openSegment (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) {y z : Fin m → ℝ}
    (hy : y ∈ kinematicRegion c) (hz : z ∈ activeFace c y) :
    ∃ w ∈ kinematicRegion c, y ∈ openSegment ℝ z w := by
  classical
  let pos := (properIntervals m).filter (fun I => 0 < slack c y I)
  let vals : Finset ℝ := insert 1 (pos.image (slack c y))
  have hVals : vals.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let d := vals.min' hVals
  have hD : 0 < d := by
    have hMem := vals.min'_mem hVals
    change 0 < vals.min' hVals
    rcases Finset.mem_insert.mp hMem with h | h
    · exact h.symm ▸ zero_lt_one
    · obtain ⟨I, hI, hEq⟩ := Finset.mem_image.mp h
      exact hEq ▸ (Finset.mem_filter.mp hI).2
  have hC := scale_pos c hm hc
  let t := d / (2 * scale c)
  have ht : 0 < t := div_pos hD (mul_pos zero_lt_two hC)
  have htC : t * scale c = d / 2 := by
    dsimp [t]
    field_simp [ne_of_gt hC]
  let w : Fin m → ℝ := t • (y - z) + y
  have hW : w ∈ kinematicRegion c := by
    refine ⟨(slice c).smul_vsub_vadd_mem t hy.1 hz.1.1 hy.1, ?_⟩
    intro J hn hp hi
    have hWC : w = (1 + t) • y + (-t) • z := by
      funext i
      change t * (y i - z i) + y i = (1 + t) * y i + (-t) * z i
      ring
    rw [hWC, slack_combo c (1 + t) (-t) (by ring)]
    by_cases hJy : slack c y J = 0
    · rw [hJy, hz.2 J hn hp hi hJy]
      simp
    · have hPos := lt_of_le_of_ne (hy.2 J hn hp hi) (Ne.symm hJy)
      have hIndex : J ∈ pos := Finset.mem_filter.mpr
        ⟨(mem_properIntervals J).mpr ⟨hn, hp, hi⟩, hPos⟩
      have hLow : d ≤ slack c y J :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hIndex))
      have hU : slack c z J ≤ scale c :=
        slack_upper_of_region c z hm (fun I hI => (hc I hI).le)
          ((mem_slice _ _).mp hz.1.1) hz.1.2 J
      have h₁ := mul_le_mul_of_nonneg_left hU ht.le
      have h₂ := mul_nonneg ht.le hPos.le
      nlinarith only [h₁, h₂, htC, hLow, hD]
  refine ⟨w, hW, ?_⟩
  rw [openSegment_eq_image]
  let θ : ℝ := 1 / (1+t)
  have hp : 0 < 1 + t := by linarith
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one hp, (div_lt_one hp).mpr (by linarith)⟩
  refine ⟨θ, hθ, ?_⟩
  funext i
  change (1 - θ) * z i + θ * (t * (y i - z i) + y i) = y i
  dsimp [θ]
  field_simp [ne_of_gt hp]
  ring

/-- The active face is the smallest extreme subset of the region containing its anchor. -/
theorem activeFace_subset_of_isExtreme (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) {y : Fin m → ℝ}
    {F : Set (Fin m → ℝ)} (hF : IsExtreme ℝ (kinematicRegion c) F) (hy : y ∈ F) :
    activeFace c y ⊆ F := by
  intro z hz
  obtain ⟨w, hw, hSeg⟩ := anchor_openSegment c hm hc (hF.subset hy) hz
  exact hF.left_mem_of_mem_openSegment hz.1 hw hy hSeg

theorem supportFace_isExtreme (P : State m → State m → ℝ) :
    IsExtreme ℝ (stochasticRegion m) (supportFace P) := by
  refine ⟨fun Q hQ => hQ.1, ?_⟩
  intro X hX Y hY Z hZ hSeg
  refine ⟨hX, ?_⟩
  intro w v hP
  rw [openSegment_eq_image] at hSeg
  obtain ⟨t, ht, rfl⟩ := hSeg
  have hEq : (1 - t) * X w v + t * Y w v = 0 := hZ.2 w v hP
  exact zero_left_of_combo (sub_pos.mpr ht.2) ht.1.le (hX.1 _ _) (hY.1 _ _) hEq

private theorem stochastic_of_kinematic (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) {y : Fin m → ℝ}
    (hy : y ∈ kinematicRegion c) : affineKernel c y ∈ stochasticRegion m :=
  ⟨(kernel_nonneg_iff_region c y hm hc ((mem_slice _ _).mp hy.1)).mpr hy.2, kernel_sum _ _⟩

private theorem image_openSegment_mem (c : Finset (Fin m) → ℝ)
    {x y z : Fin m → ℝ} (hSeg : y ∈ openSegment ℝ x z) :
    affineKernel c y ∈ openSegment ℝ (affineKernel c x) (affineKernel c z) := by
  rw [← image_openSegment ℝ (affineKernel c) x z]
  exact ⟨y, hSeg, rfl⟩

/-- Intersecting the affine image of the slice with the anchor's support face
recovers exactly the image of the kinematic face. -/
theorem activeFace_image_eq (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) {y : Fin m → ℝ}
    (hy : y ∈ kinematicRegion c) :
    affineKernel c '' activeFace c y =
      ((slice c).map (affineKernel c) : Set (State m → State m → ℝ)) ∩
        supportFace (affineKernel c y) := by
  ext P
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨AffineSubspace.mem_map_of_mem _ hz.1.1, ?_⟩
    obtain ⟨w, hw, hSeg⟩ := anchor_openSegment c hm hc hy hz
    have hyQ : affineKernel c y ∈ supportFace (affineKernel c y) :=
      ⟨stochastic_of_kinematic c hm hc hy, fun _ _ h => h⟩
    exact (supportFace_isExtreme _).left_mem_of_mem_openSegment
      (stochastic_of_kinematic c hm hc hz.1) (stochastic_of_kinematic c hm hc hw) hyQ
      (image_openSegment_mem c hSeg)
  · rintro ⟨hImage, hSupport⟩
    obtain ⟨z, hZ, rfl⟩ := AffineSubspace.mem_map.mp hImage
    have hz : z ∈ kinematicRegion c :=
      ⟨hZ, (kernel_nonneg_iff_region c z hm hc ((mem_slice _ _).mp hZ)).mp hSupport.1.1⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    intro J hn hp hi hZero
    obtain ⟨w, hw⟩ := exists_letters J hp
    have hNotRoot : w.val ≠ [] := by
      intro he
      apply hn.ne_empty
      rw [← hw, letters, he]
      rfl
    have hEraseY : affineKernel c y w (parent w) = 0 := by
      rw [affineKernel_apply, kernel_erase _ _ (parent_child w hNotRoot), eraseRate, hw, hZero, zero_div]
    have hEraseZ := hSupport.2 w (parent w) hEraseY
    rw [affineKernel_apply, kernel_erase _ _ (parent_child w hNotRoot), eraseRate, hw] at hEraseZ
    have hC : 0 < scale c := scale_pos c hm hc
    have hm₀ : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_eq_zero_iff.mp hEraseZ).resolve_right (mul_pos hm₀ hC).ne'

/-- Active-face inclusion is preserved and reflected by inclusion of the
corresponding support faces of the stochastic polytope. -/
theorem activeFace_subset_iff_supportFace_subset (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) {y z : Fin m → ℝ}
    (hy : y ∈ kinematicRegion c) (hz : z ∈ kinematicRegion c) :
    activeFace c y ⊆ activeFace c z ↔
      supportFace (affineKernel c y) ⊆ supportFace (affineKernel c z) := by
  constructor
  · intro h P hP
    have hyz : y ∈ activeFace c z := h ⟨hy, fun _ _ _ _ h => h⟩
    have hImage : affineKernel c y ∈ affineKernel c '' activeFace c z := ⟨y, hyz, rfl⟩
    have hQ := (activeFace_image_eq c hm hc hz) ▸ hImage
    exact ⟨hP.1, fun w v he => hP.2 w v (hQ.2.2 w v he)⟩
  · intro h w hw
    have hImage : affineKernel c w ∈ affineKernel c '' activeFace c y := ⟨w, hw, rfl⟩
    rw [activeFace_image_eq c hm hc hy] at hImage
    have hImage' : affineKernel c w ∈ affineKernel c '' activeFace c z := by
      rw [activeFace_image_eq c hm hc hz]
      exact ⟨hImage.1, h hImage.2⟩
    obtain ⟨u, hu, he⟩ := hImage'
    have hEq := affineKernel_injective c hm (scale_pos c hm hc) he
    exact hEq ▸ hu

theorem kinematicRegion_convex (c : Finset (Fin m) → ℝ) : Convex ℝ (kinematicRegion c) := by
  apply convex_iff_add_mem.mpr
  intro y hy z hz a b ha hb hab
  refine ⟨(mem_slice _ _).mpr ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [((mem_slice _ _).mp hy.1), ((mem_slice _ _).mp hz.1), ← add_mul, hab, one_mul]
  · intro J hn hp hi
    rw [slack_combo c a b hab]
    exact add_nonneg (mul_nonneg ha (hy.2 J hn hp hi)) (mul_nonneg hb (hz.2 J hn hp hi))

theorem activeFace_convex (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ) :
    Convex ℝ (activeFace c y) := by
  apply convex_iff_add_mem.mpr
  intro x hx z hz a b ha hb hab
  refine ⟨(convex_iff_add_mem.mp (kinematicRegion_convex c)) hx.1 hz.1 ha hb hab, ?_⟩
  intro J hn hp hi hy
  rw [slack_combo c a b hab, hx.2 J hn hp hi hy, hz.2 J hn hp hi hy]
  simp

private theorem exists_anchor_for (c : Finset (Fin m) → ℝ)
    {F : Set (Fin m → ℝ)} (hF : F ⊆ kinematicRegion c) (hConvex : Convex ℝ F)
    (hNonempty : F.Nonempty) (S : Finset (Finset (Fin m))) (hSub : S ⊆ properIntervals m) :
    ∃ y ∈ F, ∀ J ∈ S, (∃ z ∈ F, 0 < slack c z J) → 0 < slack c y J := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy⟩ := hNonempty
    exact ⟨y, hy, by simp⟩
  | @insert J S hJS ih =>
    obtain ⟨x, hx, hX⟩ := ih (fun I hI => hSub (Finset.mem_insert_of_mem hI))
    by_cases hJ : ∃ z ∈ F, 0 < slack c z J
    · obtain ⟨z, hz, hzJ⟩ := hJ
      let a : ℝ := 1/2
      have ha : 0 < a := by norm_num [a]
      have haa : a + a = 1 := by norm_num [a]
      refine ⟨a • x + a • z, (convex_iff_add_mem.mp hConvex) hx hz ha.le ha.le haa, ?_⟩
      intro I hI hPossible
      obtain ⟨hn, hp, hi⟩ := (mem_properIntervals I).mp (hSub hI)
      rw [slack_combo c a a haa]
      rcases Finset.mem_insert.mp hI with he | hI
      · rw [he]
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le ((hF hx).2 J (he ▸ hn) (he ▸ hp) (he ▸ hi)))
          (mul_pos ha hzJ)
      · exact add_pos_of_pos_of_nonneg (mul_pos ha (hX I hI hPossible))
          (mul_nonneg ha.le ((hF hz).2 I hn hp hi))
    · refine ⟨x, hx, ?_⟩
      intro I hI hPossible
      rcases Finset.mem_insert.mp hI with rfl | hi
      · exact (hJ hPossible).elim
      · exact hX I hi hPossible

/-- Every nonempty convex face has an anchor whose tight inequalities are
exactly the inequalities that vanish throughout the face. -/
theorem exists_activeFace_of_isExtreme (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Set (Fin m → ℝ)} (hF : IsExtreme ℝ (kinematicRegion c) F)
    (hConvex : Convex ℝ F) (hNonempty : F.Nonempty) :
    ∃ y ∈ F, F = activeFace c y := by
  obtain ⟨y, hy, hY⟩ := exists_anchor_for c hF.subset hConvex hNonempty (properIntervals m)
    (Finset.Subset.refl _)
  refine ⟨y, hy, Set.Subset.antisymm ?_ (activeFace_subset_of_isExtreme c hm hc hF hy)⟩
  intro z hz
  refine ⟨hF.subset hz, ?_⟩
  intro J hn hp hi hZero
  by_contra! hZ
  have hPos := lt_of_le_of_ne ((hF.subset hz).2 J hn hp hi) (Ne.symm hZ)
  have hYPos := hY J ((mem_properIntervals J).mpr ⟨hn, hp, hi⟩) ⟨z, hz, hPos⟩
  rw [hZero] at hYPos
  exact (lt_irrefl _ hYPos)

/-- The affine image of any nonempty convex face can be recovered by intersecting
the full affine section with a support face of the stochastic polytope. -/
theorem face_image_eq_support_section (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Set (Fin m → ℝ)} (hF : IsExtreme ℝ (kinematicRegion c) F)
    (hConvex : Convex ℝ F) (hNonempty : F.Nonempty) :
    ∃ y ∈ F, affineKernel c '' F =
      ((slice c).map (affineKernel c) : Set (State m → State m → ℝ)) ∩
        supportFace (affineKernel c y) := by
  obtain ⟨y, hy, hY⟩ := exists_activeFace_of_isExtreme c hm hc hF hConvex hNonempty
  exact ⟨y, hy, hY ▸ activeFace_image_eq c hm hc (hF.subset hy)⟩

private theorem stochastic_entry_le_one {P : State m → State m → ℝ}
    (hP : P ∈ stochasticRegion m) (w v : State m) : P w v ≤ 1 := by
  have hh : P w v ≤ ∑ u, P w u := Finset.single_le_sum (fun u _ => hP.1 w u) (Finset.mem_univ v)
  rw [hP.2] at hh
  exact hh

/-- Any ambient extreme subset containing a stochastic matrix contains its
support face. In particular the support face is the smallest ambient face. -/
theorem supportFace_subset_of_isExtreme {P : State m → State m → ℝ}
    {G : Set (State m → State m → ℝ)} (hG : IsExtreme ℝ (stochasticRegion m) G) (hP : P ∈ G) :
    supportFace P ⊆ G := by
  classical
  intro Q hQ
  have hPS := hG.subset hP
  let pos := (Finset.univ : Finset (State m × State m)).filter (fun u => 0 < P u.1 u.2)
  let vals := insert (1 : ℝ) (pos.image fun u => P u.1 u.2)
  have hv : vals.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let d := vals.min' hv
  have hd : 0 < d := by
    change 0 < vals.min' hv
    rcases Finset.mem_insert.mp (vals.min'_mem hv) with he | he
    · exact he.symm ▸ zero_lt_one
    · obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp he
      exact hx' ▸ (Finset.mem_filter.mp hx).2
  let t := d / 2
  have ht : 0 < t := half_pos hd
  let W : State m → State m → ℝ := t • (P - Q) + P
  have hW : W ∈ stochasticRegion m := by
    constructor
    · intro w v
      change 0 ≤ t * (P w v - Q w v) + P w v
      by_cases he : P w v = 0
      · rw [he, hQ.2 w v he]
        simp
      · have hPos := lt_of_le_of_ne (hPS.1 w v) (Ne.symm he)
        have hX : (w,v) ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPos⟩
        have hLow : d ≤ P w v :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hX))
        have hU := mul_le_mul_of_nonneg_left (stochastic_entry_le_one hQ.1 w v) ht.le
        have hNonneg := mul_nonneg ht.le hPos.le
        have hp : t = d / 2 := rfl
        nlinarith only [hLow, hU, hNonneg, hp, hd]
    · intro w
      change ∑ v, (t * (P w v - Q w v) + P w v) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hPS.2 w, hQ.1.2 w]
      ring
  have hSeg : P ∈ openSegment ℝ Q W := by
    rw [openSegment_eq_image]
    let θ := (1 : ℝ) / (1+t)
    have hPos : 0 < 1+t := by linarith
    refine ⟨θ, ⟨div_pos zero_lt_one hPos, (div_lt_one hPos).mpr (by linarith)⟩, ?_⟩
    funext w v
    change (1 - θ) * Q w v + θ * (t * (P w v - Q w v) + P w v) = P w v
    dsimp [θ]
    field_simp [ne_of_gt hPos]
    ring
  exact hG.left_mem_of_mem_openSegment hQ.1 hW hP hSeg

/-- Every nonempty kinematic face has its image recovered by intersection with
the smallest ambient extreme set containing that face's image. -/
theorem face_image_smallest_support_section (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {F : Set (Fin m → ℝ)} (hF : IsExtreme ℝ (kinematicRegion c) F)
    (hConvex : Convex ℝ F) (hNonempty : F.Nonempty) :
    ∃ y ∈ F,
      affineKernel c '' F = ((slice c).map (affineKernel c) : Set (State m → State m → ℝ)) ∩
        supportFace (affineKernel c y) ∧
      IsExtreme ℝ (stochasticRegion m) (supportFace (affineKernel c y)) ∧
      ∀ G, IsExtreme ℝ (stochasticRegion m) G → affineKernel c '' F ⊆ G →
        supportFace (affineKernel c y) ⊆ G := by
  obtain ⟨y, hy, hImage⟩ := face_image_eq_support_section c hm hc hF hConvex hNonempty
  refine ⟨y, hy, hImage, supportFace_isExtreme _, ?_⟩
  intro G hG hSub
  exact supportFace_subset_of_isExtreme hG (hSub ⟨y, hy, rfl⟩)

/-- An ambient face cuts out an extreme subset in the original coordinates. -/
theorem ambient_face_preimage_isExtreme (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {G : Set (State m → State m → ℝ)} (hG : IsExtreme ℝ (stochasticRegion m) G) :
    IsExtreme ℝ (kinematicRegion c) {y ∈ kinematicRegion c | affineKernel c y ∈ G} := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro x hx z hz y hy hSeg
  exact ⟨hx, hG.left_mem_of_mem_openSegment
    (stochastic_of_kinematic c hm hc hx) (stochastic_of_kinematic c hm hc hz) hy.2
    (image_openSegment_mem c hSeg)⟩

/-- Conversely, intersecting any ambient stochastic face with the affine slice
is the affine image of its section face in the kinematic coordinates. -/
theorem ambient_face_section_eq_image (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    {G : Set (State m → State m → ℝ)} (hG : IsExtreme ℝ (stochasticRegion m) G) :
    ((slice c).map (affineKernel c) : Set (State m → State m → ℝ)) ∩ G =
      affineKernel c '' {y ∈ kinematicRegion c | affineKernel c y ∈ G} := by
  ext P
  constructor
  · rintro ⟨hImg, hP⟩
    obtain ⟨y, hy, rfl⟩ := AffineSubspace.mem_map.mp hImg
    refine ⟨y, ⟨⟨hy, ?_⟩, hP⟩, rfl⟩
    exact (kernel_nonneg_iff_region c y hm hc ((mem_slice _ _).mp hy)).mp (hG.subset hP).1
  · rintro ⟨y, hy, rfl⟩
    exact ⟨AffineSubspace.mem_map_of_mem _ hy.1.1, hy.2⟩

theorem supportFace_convex (P : State m → State m → ℝ) : Convex ℝ (supportFace P) := by
  apply convex_iff_add_mem.mpr
  intro X hX Y hY a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w v
    change 0 ≤ a * X w v + b * Y w v
    exact add_nonneg (mul_nonneg ha (hX.1.1 w v)) (mul_nonneg hb (hY.1.1 w v))
  · intro w
    change ∑ v, (a * X w v + b * Y w v) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hX.1.2 w, hY.1.2 w, mul_one, mul_one, hab]
  · intro w v hP
    change a * X w v + b * Y w v = 0
    simp [hX.2 w v hP, hY.2 w v hP]

theorem ambient_face_preimage_convex (c : Finset (Fin m) → ℝ)
    {G : Set (State m → State m → ℝ)} (hG : Convex ℝ G) :
    Convex ℝ {y ∈ kinematicRegion c | affineKernel c y ∈ G} :=
  (kinematicRegion_convex c).inter (Convex.affine_preimage (affineKernel c) hG)

/-- A nonempty convex face of the kinematic region, ordered by inclusion. -/
abbrev KinematicFace (c : Finset (Fin m) → ℝ) :=
  {F : Set (Fin m → ℝ) // F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ (kinematicRegion c) F}

/-- A convex face of the ambient stochastic polytope, ordered by inclusion. -/
abbrev StochasticFace (m : ℕ) :=
  {G : Set (State m → State m → ℝ) // Convex ℝ G ∧ IsExtreme ℝ (stochasticRegion m) G}

private noncomputable def faceAnchor (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (F : KinematicFace c) : Fin m → ℝ :=
  Classical.choose (exists_activeFace_of_isExtreme c hm hc F.property.2.2
    F.property.2.1 F.property.1)

private theorem faceAnchor_spec (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (F : KinematicFace c) :
    faceAnchor c hm hc F ∈ F.val ∧ F.val = activeFace c (faceAnchor c hm hc F) :=
  Classical.choose_spec (exists_activeFace_of_isExtreme c hm hc F.property.2.2
    F.property.2.1 F.property.1)

/-- The nonempty kinematic face order embeds into the ambient stochastic face
order by sending a face to the smallest support face that contains its image. -/
noncomputable def faceEmbedding (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) : KinematicFace c ↪o StochasticFace m :=
  OrderEmbedding.ofMapLEIff
    (fun F => ⟨supportFace (affineKernel c (faceAnchor c hm hc F)),
      supportFace_convex _, supportFace_isExtreme _⟩) (by
      intro F G
      have hF := faceAnchor_spec c hm hc F
      have hG := faceAnchor_spec c hm hc G
      change supportFace (affineKernel c (faceAnchor c hm hc F)) ⊆
        supportFace (affineKernel c (faceAnchor c hm hc G)) ↔ F.val ⊆ G.val
      have hRel := activeFace_subset_iff_supportFace_subset c hm hc
        (F.property.2.2.subset hF.1) (G.property.2.2.subset hG.1)
      exact hRel.symm.trans (by simp only [← hF.2, ← hG.2]))

theorem faceEmbedding_section (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (F : KinematicFace c) :
    affineKernel c '' F.val = ((slice c).map (affineKernel c) : Set (State m → State m → ℝ)) ∩
      (faceEmbedding c hm hc F).val := by
  have hF := faceAnchor_spec c hm hc F
  change affineKernel c '' F.val = _ ∩ supportFace (affineKernel c (faceAnchor c hm hc F))
  exact (congrArg (fun S => affineKernel c '' S) hF.2).trans
    (activeFace_image_eq c hm hc (F.property.2.2.subset hF.1))

end MarkovScattering.WordGeometry
