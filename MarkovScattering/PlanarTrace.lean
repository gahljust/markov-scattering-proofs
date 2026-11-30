import MarkovScattering.FirstReturn
import MarkovScattering.WordAffineSlice
import MarkovScattering.WordPlanarTrees

/-!
# The planar cubic tree formula from first-return probabilities

There are `m = n - 2` gap labels for `n` external legs. The left side of the main
theorem takes the first moment of the first-return distribution of the traced word
kernel. The right side enumerates independently defined planar binary trees, with
one reciprocal interval slack for each internal channel.
-/

namespace MarkovScattering

open WordChain WordGeometry FiniteReturn

noncomputable section

variable {m : ℕ}

def wordModel (hm : 0 < m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) : RootedChain (State m) where
  P := kernel D C
  mass := WordChain.mass D C
  root := root hm
  nonneg := kernel_nonneg D C hp.1 (fun S hS hs => (hp.2 S hS hs).le) hu
  rowSum := kernel_sum D C
  positive := mass_pos D C hp
  stationary := mass_stationary D C hp.1.ne' (fun S hS hs => (hp.2 S hS hs).ne')
  toRoot := reaches_root D C hp hm

/-- Take actual first-hit transitions between visible words and count their steps
until the next empty word. -/
def wordTraceReturn (hm : 0 < m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) : ℝ :=
  let M := wordModel hm D C hp hu
  expectedFirstReturn (M.traceKernel (window hm)) ⟨root hm, root_mem_window hm⟩

theorem wordTraceReturn_eq (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) :
    wordTraceReturn (by omega) D C hp hu = 1 + C ^ (m-1) * rootOrderSum D Finset.univ := by
  have hm' : 0 < m := by omega
  have h := (wordModel hm' D C hp hu).trace_expectedFirstReturn (window hm') (root_mem_window hm')
  simpa only [wordTraceReturn, wordModel, mass_root, div_one, sum_window_mass D C hm' hm] using h

def planarReturn (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hy : ∑ a, y a = scale c) (hi : InInterior c y) : ℝ :=
  wordTraceReturn (by omega) (slack c y) (scale c) (positiveSlacks c y hm hc hi)
    (fun S _ _ => slack_upper_of_region c y hm (fun I hI => (hc I hI).le) hy hi.inRegion S)

/-- On every interior positive slice and for every multiplicity `n=m+2 ≥ 4`,
the mean return in trace steps is one plus the scaled planar scalar amplitude. -/
theorem planar_trace_return_eq_tree_amplitude (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hy : ∑ a, y a = scale c) (hi : InInterior c y) :
    planarReturn hm c y hc hy hi =
      1 + scale c ^ (m-1) * WordPlanarTrees.amplitude (slack c y) Finset.univ := by
  unfold planarReturn
  rw [wordTraceReturn_eq hm]
  rw [WordPlanarTrees.rootOrderSum_eq_amplitude _ _ (interval_univ m) (slack_additive c y)]
  intro T hT ht
  exact ((positiveSlacks c y hm hc hi).2 T ht hT.ne).ne'

end
end MarkovScattering
