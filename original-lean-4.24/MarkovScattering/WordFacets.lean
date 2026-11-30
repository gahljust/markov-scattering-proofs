import MarkovScattering.WordFaceIncidence
import MarkovScattering.WordFacetWitness
import MarkovScattering.WordSixPointShape

namespace MarkovScattering.WordGeometry

variable {m : ℕ}

/-- The face on which one proper interval inequality is tight. -/
def intervalFace (c : Finset (Fin m) → ℝ) (J : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {y ∈ kinematicRegion c | slack c y J = 0}

/-- A facet is a maximal proper nonempty face, ordered by inclusion. -/
def IsFacet (c : Finset (Fin m) → ℝ) (F : Set (Fin m → ℝ)) : Prop :=
  F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ (kinematicRegion c) F ∧ F ≠ kinematicRegion c ∧
    ∀ G, Convex ℝ G → IsExtreme ℝ (kinematicRegion c) G → F ⊆ G →
      G ≠ kinematicRegion c → F = G

private theorem proper_face_has_active (c : Finset (Fin m) → ℝ) {y : Fin m → ℝ}
    (h : activeFace c y ≠ kinematicRegion c) :
    ∃ J, J.Nonempty ∧ J ≠ Finset.univ ∧ Interval J ∧ slack c y J = 0 := by
  classical
  by_contra! hn
  apply h
  apply Set.Subset.antisymm (fun z hz => hz.1)
  intro z hz
  exact ⟨hz, fun J hJ hp hI he => (hn J hJ hp hI he).elim⟩

theorem intervalFace_isFacet (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (J : Finset (Fin m)) (hJ : J.Nonempty) (hp : J ≠ Finset.univ) (hi : Interval J) :
    IsFacet c (intervalFace c J) := by
  obtain ⟨y, hySum, hyR, hyZero, hyRest⟩ := exists_single_facet c hc J hi
  have hy : y ∈ intervalFace c J := ⟨⟨hySum, hyR⟩, hyZero⟩
  have hFace : intervalFace c J = activeFace c y := by
    apply Set.Subset.antisymm
    · intro z hz
      refine ⟨hz.1, ?_⟩
      intro I hn hp' hI hz'
      by_cases he : I = J
      · rw [he]; exact hz.2
      · exact ((hyRest I hn hp' hI he).ne' hz').elim
    · intro z hz
      exact ⟨hz.1, hz.2 J hJ hp hi hyZero⟩
  refine ⟨⟨y, hy⟩, hFace.symm ▸ activeFace_convex c y,
    hFace.symm ▸ activeFace_isExtreme c y, ?_, ?_⟩
  · intro he
    obtain ⟨z, hzSum, hz⟩ := exists_interior c hc
    have hZ : z ∈ intervalFace c J :=
      he.symm ▸ (show z ∈ kinematicRegion c from ⟨hzSum, hz.inRegion⟩)
    exact (hz J hJ hp hi).ne' hZ.2
  · intro G hConvex hG hSub hProper
    obtain ⟨z, hz, hG'⟩ := exists_activeFace_of_isExtreme c hm hc hG hConvex ⟨y, hSub hy⟩
    obtain ⟨I, hI, hIp, hIc, hZero⟩ := proper_face_has_active c (hG' ▸ hProper)
    have hY : y ∈ activeFace c z := hG' ▸ hSub hy
    have he : I = J := by
      by_contra hn
      exact (hyRest I hI hIp hIc hn).ne' (hY.2 I hI hIp hIc hZero)
    apply Set.Subset.antisymm hSub
    intro x hx
    have hx' : x ∈ activeFace c z := hG' ▸ hx
    exact ⟨hx'.1, he ▸ hx'.2 I hI hIp hIc hZero⟩

theorem isFacet_iff_intervalFace (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (F : Set (Fin m → ℝ)) :
    IsFacet c F ↔ ∃ J, J.Nonempty ∧ J ≠ Finset.univ ∧ Interval J ∧ F = intervalFace c J := by
  constructor
  · rintro ⟨hNonempty, hConvex, hF, hProper, hMax⟩
    obtain ⟨y, hy, he⟩ := exists_activeFace_of_isExtreme c hm hc hF hConvex hNonempty
    obtain ⟨J, hn, hp, hi, hZero⟩ := proper_face_has_active c (he ▸ hProper)
    have hFacet := intervalFace_isFacet c hm hc J hn hp hi
    refine ⟨J, hn, hp, hi, hMax _ hFacet.2.1 hFacet.2.2.1 ?_ hFacet.2.2.2.1⟩
    intro x hx
    have hx' : x ∈ activeFace c y := he ▸ hx
    exact ⟨hx'.1, hx'.2 J hn hp hi hZero⟩
  · rintro ⟨J, hJ, hp, hi, rfl⟩
    exact intervalFace_isFacet c hm hc J hJ hp hi

theorem intervalFace_injOn (c : Finset (Fin m) → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    Set.InjOn (intervalFace c) {J | J.Nonempty ∧ J ≠ Finset.univ ∧ Interval J} := by
  intro I hI J hJ he
  by_contra hn
  obtain ⟨y, hSum, hR, hZero, hRest⟩ := exists_single_facet c hc I hI.2.2
  have hy : y ∈ intervalFace c I := ⟨⟨hSum, hR⟩, hZero⟩
  have hY : y ∈ intervalFace c J := he ▸ hy
  exact (hRest J hJ.1 hJ.2.1 hJ.2.2 (Ne.symm hn)).ne' hY.2

end MarkovScattering.WordGeometry

namespace MarkovScattering.WordSixPointShape

open WordGeometry

/-- The unit-weight six-point region has exactly nine maximal proper faces. -/
theorem facets_card :
    ({F : Set (Fin 4 → ℝ) | IsFacet unitWeights F}).ncard = 9 := by
  classical
  have hC : ∀ I ∈ intervalTerms Finset.univ, 0 < unitWeights I := fun _ _ => zero_lt_one
  have hSet : {F : Set (Fin 4 → ℝ) | IsFacet unitWeights F} =
      (↑(properIntervals.image (intervalFace unitWeights)) : Set (Set (Fin 4 → ℝ))) := by
    ext F
    change IsFacet unitWeights F ↔ F ∈ properIntervals.image (intervalFace unitWeights)
    rw [isFacet_iff_intervalFace unitWeights (by decide) hC, Finset.mem_image]
    constructor
    · rintro ⟨J, hn, hp, hi, he⟩
      exact ⟨J, (properIntervals_iff J).mp ⟨hn,hp,hi⟩, he.symm⟩
    · rintro ⟨J, hJ, he⟩
      obtain ⟨hn,hp,hi⟩ := (properIntervals_iff J).mpr hJ
      exact ⟨J, hn, hp, hi, he.symm⟩
  rw [hSet, Set.ncard_coe_finset, Finset.card_image_of_injOn, properIntervals_card]
  intro I hI J hJ he
  exact intervalFace_injOn unitWeights hC ((properIntervals_iff I).mpr hI)
    ((properIntervals_iff J).mpr hJ) he

end MarkovScattering.WordSixPointShape
