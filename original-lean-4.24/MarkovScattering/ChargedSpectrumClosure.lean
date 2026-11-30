import MarkovScattering.ChargedSpectrumPhysicalProbe
import MarkovScattering.ChargedSpectrumPerturbation
import MarkovScattering.ChargedSpectrumReversible

/-! Closing the finite shared-site inverse problem. The same assignment of
sites suffices at all orders and for every new common finite regulator. -/
namespace MarkovScattering.ChargedSpectrum.Sites
noncomputable section
open Matrix Perturbation
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {P Q : Matrix A A ℂ}

def Frame.physicalRead (F : Frame P) (offset scale : ℝ) (a b c : A) : ℂ :=
  let s := commonPhysicalEnergy (F.mass offset scale) offset
  SpeciesTree.observe (F.speciesData offset scale (physicalProbeDatum s) (F.neutralPreparation b c)) Finset.univ 0 a

/-- A source stated in the same measured mode coordinates as the probes. -/
def Frame.siteSource (F : Frame P) {n : ℕ} (source : Fin n → B → A → ℂ) (i : Fin n) (x : B × A) : ℂ :=
  (F.synth *ᵥ source i x.1) x.2

/-- A finite array of signed four-leg readings determines the walk and
every unnormalized, finite-regulator perturbative coefficient of this cubic
scalar model. The row-stochastic models have a constant on-shell neutral
preparation at the common offset. Each external tuple has real COM momenta
at the same s and t. The microscopic site relabelling is uniform in the
order, the regulator and the external sources. -/
theorem physical_data_determine_model (F : Frame P) (H : Frame Q) (offset scale : ℝ)
    (hmid : 0 ≤ offset) (hs : 0 < scale) (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale) (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    (π ρ : A → ℝ) (hF : ∀ a x, F.analyze a x = star (F.synth x a)*(π x : ℂ))
    (hH : ∀ a x, H.analyze a x = star (H.synth x a)*(ρ x : ℂ)) :
    let μ := F.mass offset scale
    let s := commonPhysicalEnergy μ offset
    (∀ a b c, PhysicalProbe (μ b) offset (μ c) (μ a) s (-s/2)) ∧
      ∃ E : A ≃ A, (∀ x y, Q x y = P (E x) (E y)) ∧ (∀ x, ρ x = π (E x)) ∧
        ∀ (n v : ℕ) (T : Matrix B B ℂ) (source : Fin n → B → A → ℂ),
          coefficient n v T Q ρ offset scale (H.siteSource source) =
          coefficient n v T P π offset scale (F.siteSource source) := by
  let X := physicalProbeDatum (commonPhysicalEnergy (F.mass offset scale) offset)
  have reg (b c : A) : probeWeight (F.mass offset scale) X b c ≠ 0 :=
    physicalProbeWeight_ne_zero _ _ _ _ (commonPhysicalEnergy_pos _ _)
      (mass_le_commonPhysicalEnergy _ _ _) (mass_le_commonPhysicalEnergy _ _ _) (hpos c)
  have eqRead (a b c : A) : SpeciesTree.observe (F.speciesData offset scale X (F.neutralPreparation b c)) Finset.univ 0 a =
      SpeciesTree.observe (H.speciesData offset scale X (H.neutralPreparation b c)) Finset.univ 0 a := by
    have h := congrFun (congrFun (congrFun readings a) b) c
    simpa only [Frame.physicalRead,← mass,X] using h
  obtain ⟨E,hk,hw,hmode⟩ := walk_from_neutral_probes F H hs.ne' mass X reg eqRead π ρ hF hH
  refine ⟨fun a b c => (F.physical_neutral_probe offset scale hmid hpos a b c).1,E,hk,hw,?_⟩
  intro n v T source
  have hsrc : H.siteSource source = fun i (x : B × A) => F.siteSource source i (x.1,E x.2) := by
    funext i x
    simp only [Frame.siteSource,mulVec,dotProduct,hmode]
  rw [hsrc,all_orders_relabel n v T E hk hw]

end
end MarkovScattering.ChargedSpectrum.Sites
