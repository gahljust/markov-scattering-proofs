import MarkovScattering.ChargedSpectrumClosure

/-!
Termwise form of the ordered-tree prediction. This corollary composes the
public probe reconstruction and its nonzero real-calibration factor.
-/

namespace MarkovScattering.ChargedSpectrum.Sites

open Matrix WordPlanarTrees

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]
variable {P Q : Matrix A A ℂ}

theorem physical_data_determine_ordered_tree (F : Frame P) (H : Frame Q)
    (offset scale : ℝ) (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale)
    (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    {m : ℕ} (X : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ)
    (tree : Tree m) (i : ℕ) (a : A) :
    SpeciesTree.diagramCurrent
        (F.speciesData offset scale X (fun j => F.synth *ᵥ external j)) tree i a =
      SpeciesTree.diagramCurrent
        (H.speciesData offset scale X (fun j => H.synth *ᵥ external j)) tree i a := by
  let s := commonPhysicalEnergy (F.mass offset scale) offset
  let probe := physicalProbeDatum s
  have nonzero (b c : A) : probeWeight (F.mass offset scale) probe b c ≠ 0 :=
    physicalProbeWeight_ne_zero _ _ _ _ (commonPhysicalEnergy_pos _ _)
      (mass_le_commonPhysicalEnergy _ _ _) (mass_le_commonPhysicalEnergy _ _ _) (hpos c)
  have readF (a b c : A) :
      F.physicalRead offset scale a b c =
        SpeciesTree.observe (F.speciesData offset scale probe (F.neutralPreparation b c))
          Finset.univ 0 a := rfl
  have readH (a b c : A) :
      F.physicalRead offset scale a b c =
        SpeciesTree.observe (H.speciesData offset scale probe (H.neutralPreparation b c))
          Finset.univ 0 a := by
    have h := congrFun (congrFun (congrFun readings a) b) c
    simpa only [Frame.physicalRead, ← mass, probe, s] using h
  have reconstructedF :=
    dataFromNeutralProbe_eq F offset scale probe _ readF nonzero X external
  have reconstructedH :=
    dataFromNeutralProbe_eq H offset scale probe _ readH
      (by simpa only [← mass] using nonzero) X external
  rw [← mass, reconstructedF] at reconstructedH
  rw [reconstructedH]

end
end MarkovScattering.ChargedSpectrum.Sites
