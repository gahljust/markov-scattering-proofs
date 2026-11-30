import MarkovScattering.ParallelLoops

/-! Every edge of a graph may be replaced by a bundle of parallel lines.
Summing each bundle's energies preserves the entire stochastic experiment
on vertex subsets, for every choice of the external frequencies. -/

namespace MarkovScattering.EdgeJobs.Network
noncomputable section
variable {m : ℕ} {E : Type*} [Fintype E] {F : E → Type*} [∀ e, Fintype (F e)]
variable (s t : E → Fin m) (w : (e : E) → F e → ℝ)

def expandedBundles : Network m (Sigma F) where
  source i := s i.1
  target i := t i.1
  energy i := w i.1 i.2

def mergedBundles : Network m E where
  source := s
  target := t
  energy e := ∑ i, w e i

theorem bundle_cut (S : Finset (Fin m)) :
    (expandedBundles s t w).cut S = (mergedBundles s t w).cut S := by
  classical
  unfold cut
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : s e ∈ S ↔ t e ∈ S <;> simp [crossing,expandedBundles,mergedBundles,h]

theorem bundle_scale :
    (expandedBundles s t w).scale = (mergedBundles s t w).scale := by
  simp [scale,expandedBundles,mergedBundles,Fintype.sum_sigma]

theorem bundle_denominator (x : Fin m → ℝ) :
    (expandedBundles s t w).denominator x = (mergedBundles s t w).denominator x := by
  funext S
  simp only [denominator,bundle_cut]

/-- Entrywise equality of the positive transition matrices, including the
probabilities of the auxiliary phase labels. -/
theorem bundle_kernel (x : Fin m → ℝ) :
    FourPhase.kernel (RegulatedPlanar.deletion ((expandedBundles s t w).denominator x)) =
      FourPhase.kernel (RegulatedPlanar.deletion ((mergedBundles s t w).denominator x)) := by
  rw [bundle_denominator]

theorem bundle_readout (x : Fin m → ℝ) :
    (expandedBundles s t w).phaseReadout x = (mergedBundles s t w).phaseReadout x := by
  simp only [phaseReadout,bundle_denominator]

theorem bundle_integral (x : Fin m → ℝ) :
    (expandedBundles s t w).timeOrderedIntegral x = (mergedBundles s t w).timeOrderedIntegral x := by
  simp only [timeOrderedIntegral,bundle_denominator]

end
end MarkovScattering.EdgeJobs.Network
