import MarkovScattering.ChargedSpectrumGeometry
import MarkovScattering.WordAffineSlice

/-! Even when the four-leg spectral condition fails, a complete table of
consecutive inverse propagators determines a unique normalized interval
description. Positivity of its inferred coefficients is a separate test. -/

namespace MarkovScattering.ChargedSpectrum.Intervals
noncomputable section
open WordGeometry WordPlanarTrees Filter Topology
variable {m : ℕ}

def adjacent (D : Finset (Fin m) → ℝ) (i : Fin m) := D {i}

private def properTerms (S : Finset (Fin m)) := (intervalTerms S).erase S

private theorem proper_smaller {S J : Finset (Fin m)} (h : J ∈ properTerms S) : J.card < S.card := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨((mem_intervalTerms J S).mp hmem).1,hne⟩)

/-- Invert the triangular relation that expresses each channel slack as
the singleton sum minus the contained nonsingleton interval coefficients. -/
def coefficient (D : Finset (Fin m) → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∑ i ∈ S, adjacent D i) - D S - ∑ J ∈ (properTerms S).attach, coefficient D J.val
termination_by S.card
decreasing_by exact proper_smaller J.property

theorem recovers (D : Finset (Fin m) → ℝ) {S : Finset (Fin m)} (hn : S.Nonempty) (hi : Interval S) :
    slack (coefficient D) (adjacent D) S = D S := by
  by_cases hc : 2 ≤ S.card
  · have hs : S ∈ intervalTerms S := (mem_intervalTerms _ _).mpr ⟨Finset.Subset.refl _,hc,hi⟩
    have he := Finset.sum_erase_add (intervalTerms S) (coefficient D) hs
    change (∑ J ∈ properTerms S, coefficient D J) + coefficient D S = _ at he
    unfold slack
    rw [← he,coefficient.eq_1 D S,Finset.sum_attach]
    ring
  · have h1 : S.card = 1 := by have := Finset.card_pos.mpr hn; omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    exact slack_singleton _ _ _

/-- Agreement on all interval slacks forces all singleton coordinates and
all coefficients used by the geometry to agree. -/
theorem unique (D : Finset (Fin m) → ℝ) (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (h : ∀ S, S.Nonempty → Interval S → slack c y S = D S) :
    y = adjacent D ∧ ∀ S ∈ intervalTerms Finset.univ, c S = coefficient D S := by
  have hy : y = adjacent D := by
    funext i
    simpa only [slack_singleton,adjacent] using h {i} (Finset.singleton_nonempty _) (interval_singleton _)
  refine ⟨hy,?_⟩
  subst y
  have aux (n : ℕ) : ∀ S : Finset (Fin m), S.card = n → S ∈ intervalTerms Finset.univ →
      c S = coefficient D S := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hc hS
      obtain ⟨_,hn,hI⟩ := (mem_intervalTerms _ _).mp hS
      have hmem : S ∈ intervalTerms S := (mem_intervalTerms _ _).mpr ⟨Finset.Subset.refl _,hn,hI⟩
      have he := h S (Finset.card_pos.mp (by omega)) hI
      have ht := Finset.sum_erase_add (intervalTerms S) c hmem
      have smaller : (∑ J ∈ properTerms S, c J) = ∑ J ∈ properTerms S, coefficient D J := by
        apply Finset.sum_congr rfl
        intro J hj
        have hh := ((mem_intervalTerms J S).mp (Finset.mem_erase.mp hj).2)
        exact ih J.card (hc ▸ proper_smaller hj) J rfl ((mem_intervalTerms _ _).mpr ⟨Finset.subset_univ _,hh.2⟩)
      change (∑ J ∈ properTerms S, c J) + c S = _ at ht
      rw [smaller] at ht
      rw [coefficient.eq_1 D S,Finset.sum_attach]
      unfold slack at he
      linarith
  exact fun S hS => aux _ S rfl hS

theorem affine_test (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ)
    (positive : ∀ S ∈ intervalTerms Finset.univ, 0 < coefficient D S) :
    ((slice (coefficient D)).map (affineKernel (coefficient D)) : Set _) ∩ stochasticRegion m =
      affineKernel (coefficient D) '' {y | y ∈ slice (coefficient D) ∧ InRegion (coefficient D) y} :=
  affine_section _ hm positive

theorem closing (hm : 0 < m) (D : Finset (Fin m) → ℝ) (h : D Finset.univ = 0) :
    ∑ i, adjacent D i = scale (coefficient D) := by
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  exact sub_eq_zero.mp ((recovers D hn (interval_univ m)).trans h)

/-- Any supplied real channel table satisfying these testing inequalities
has the usual first-return realization on its inferred positive slice. -/
theorem return_from_channels (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ) (root : D Finset.univ = 0)
    (hc : ∀ S ∈ intervalTerms Finset.univ, 0 < coefficient D S)
    (hp : ∀ S, S.Nonempty → S ≠ Finset.univ → Interval S → 0 < D S) :
    planarReturn hm _ _ hc (closing (by omega) D root)
      (fun S hn hpr hi => (recovers D hn hi) ▸ hp S hn hpr hi) =
      1+scale (coefficient D)^(m-1)*amplitude D Finset.univ := by
  rw [planar_trace_return_eq_tree_amplitude,amplitude_congr_on_channels _ D (fun _ hn hi => recovers D hn hi)]

/-- With the regulated phase protocol, the channel table needs only to
avoid zeros on proper nonempty intervals. -/
theorem off_pole_from_channels (hm : 0 < m) (D : Finset (Fin m) → ℝ)
    (hp : ∀ S, S.Nonempty → S ≠ Finset.univ → Interval S → D S ≠ 0) :
    Tendsto (RegulatedPlanar.measured (slack (coefficient D) (adjacent D))) (𝓝[>] (0:ℝ))
      (𝓝 (amplitude (fun I => (D I : ℂ)) Finset.univ)) := by
  have he : amplitude (fun I => Complex.ofReal (slack (coefficient D) (adjacent D) I)) Finset.univ =
      amplitude (fun I => (D I : ℂ)) Finset.univ := amplitude_congr_on_channels _ _
      (fun _ hn hi => congrArg Complex.ofReal (recovers D hn hi))
  rw [← he]
  exact RegulatedPlanar.measured_limit hm _ (slack_additive _ _) (fun S hn hs hi => recovers D hn hi ▸ hp S hn hs hi)

end
end MarkovScattering.ChargedSpectrum.Intervals
