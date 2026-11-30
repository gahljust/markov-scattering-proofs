import MarkovScattering.InteractionSymmetryDiagrams
import MarkovScattering.InteractionSymmetrySiteChain
import MarkovScattering.InteractionSymmetryCharge

/-! True first-hit readout of the invariant tensor and its all-multiplicity
species amplitude, using the same three physical sites. -/

namespace MarkovScattering.InteractionSymmetry
open SpeciesTree WordPlanarTrees WordGeometry
open scoped BigOperators
noncomputable section

private def siteProbeWeight (_ : Fin 3) : ℝ := 1/3

private theorem siteProbeWeight_pos (a : Fin 3) : 0 < siteProbeWeight a := by
  norm_num [siteProbeWeight]

private theorem siteProbeWeight_sum : ∑ a, siteProbeWeight a = 1 := by
  norm_num [siteProbeWeight, Fin.sum_univ_three]

/-- A uniform site probe with a separate hidden intermediate copy of each site. -/
def siteProbe := refreshChain siteProbeWeight siteProbeWeight_pos siteProbeWeight_sum 0

theorem siteProbe_trace (a b : Fin 3) :
    siteProbe.traceKernel (visible (Fin 3)) (observed a) (observed b) = 1/3 := by
  exact trace_refresh siteProbeWeight siteProbeWeight_pos siteProbeWeight_sum 0 a b

/-- Direct first-hit measurement of the local singlet factor from a pair of
doublets. No singlet vertex table is supplied in this measurement. -/
theorem siteProbe_local_singlet (x y : Doublet) (a : Fin 3) :
    (∑ j, siteProbe.traceKernel (visible (Fin 3)) (observed a) (observed j) *
      (siteCoordinates x j * siteCoordinates y j)) = 2 * trivialTensor x y := by
  simp_rw [siteProbe_trace]
  rw [← Finset.mul_sum, ← site_product_singlet]
  ring

/-- A measured moment of the external profile. The first visible label is
irrelevant, as the exact two-step trace distributes uniformly on sites. -/
def traceMoment (a : Fin 3) (x : Doublet) (n : ℕ) : ℝ :=
  ∑ j, siteProbe.traceKernel (visible (Fin 3)) (observed a) (observed j) *
    (siteCoordinates x j)^n

theorem traceMoment_eq (a : Fin 3) (x : Doublet) (n : ℕ) :
    3 * traceMoment a x n = ∑ j, (siteCoordinates x j)^n := by
  unfold traceMoment
  simp_rw [siteProbe_trace]
  rw [← Finset.mul_sum]
  ring

/-- Both factors of the physical species amplitude have concrete stochastic
readouts: a tensor moment in a two-step site trace, and the normalized
scalar word return on kinematic states. -/
theorem singletObservation_eq_traceMoment_word_return {m : ℕ} (hm : 2 ≤ m)
    (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hy : ∑ j, y j = scale c) (hi : InInterior c y) (i : ℕ) (a : Fin 3)
    (x : Doublet) :
    singletObservation (fun S => ((slack c y S : ℝ) : ℂ)) x i =
      (((3 * traceMoment a x (m+1)) *
        ((planarReturn hm c y hc hy hi - 1) / scale c ^ (m-1)) : ℝ) : ℂ) := by
  unfold singletObservation
  simp_rw [site_observe_eq_amplitude]
  rw [← Finset.sum_mul]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [← scalar_observe_eq_planar _ _ i, scalar_observe_eq_normalized_return hm c y hc hy hi]
  simp only [Complex.ofReal_mul, traceMoment_eq, Complex.ofReal_sum, Complex.ofReal_pow]

end
end MarkovScattering.InteractionSymmetry
