import MarkovScattering.ParticleFamilyE8Readout
import MarkovScattering.ChargedSpectrumReversible
import MarkovScattering.ChargedSpectrumSectors

/-! The same finite E8 reflection process supplies the reversible site matrix
and the shared-site scalar amplitudes. Root-state components are physical
supports in that finite model. An arbitrary spectral frame, especially in a
degenerate gain space, need not attach a component to each mode label. -/

namespace MarkovScattering.ParticleFamily.E8

noncomputable section

open ChargedSpectrum.Sites Matrix WordPlanarTrees
open scoped BigOperators

/-- Normalized uniform site weights for a finite reflection process. -/
def uniformSiteWeight (X : Type*) [Fintype X] (_ : X) : ℝ :=
  (Fintype.card X : ℝ)⁻¹

theorem uniform_positive {X : Type*} [Fintype X] [Nonempty X] (x : X) :
    0 < uniformSiteWeight X x :=
  inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := X))

theorem uniform_total (X : Type*) [Fintype X] [Nonempty X] :
    siteWeightTotal (uniformSiteWeight X) = 1 := by
  unfold siteWeightTotal uniformSiteWeight
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_inv_cancel₀ h

/-- The actual transition matrix of a finite reflection walk. -/
def reflectionMatrix {X I : Type*} [Fintype X] [Fintype I]
    (W : ParticleWalk.Walk X I) : Matrix X X ℝ :=
  Matrix.of W.kernel

theorem reflection_detailed_balance {X I : Type*} [Fintype X] [Fintype I]
    (W : ParticleWalk.Walk X I) :
    DetailedBalance (reflectionMatrix W) (uniformSiteWeight X) := by
  intro x y
  change (Fintype.card X : ℝ)⁻¹ * W.kernel x y =
    (Fintype.card X : ℝ)⁻¹ * W.kernel y x
  rw [W.kernel_symm]

theorem reflection_uniform_stationary {X I : Type*} [Fintype X] [Fintype I]
    (W : ParticleWalk.Walk X I) (y : X) :
    ∑ x, uniformSiteWeight X x * W.kernel x y = uniformSiteWeight X y := by
  simp only [uniformSiteWeight, ← Finset.mul_sum, W.kernel_col_sum, mul_one]

/-- Uniform normalized site weights give an actual measured, shared-site
fusion tensor and an off-pole planar amplitude for every finite reflection
walk. The transition matrix need not have one globally accessible root. -/
theorem reflection_planar {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [Nonempty X]
    (W : ParticleWalk.Walk X I) {m : ℕ} (b scale : ℝ) (hs : 0 ≤ scale)
    (virtuality : Finset (Fin m) → ℝ) (external : ℕ → X → ℂ)
    (hout : ∀ S, S.Nonempty → S ≠ Finset.univ → WordGeometry.Interval S →
      virtuality S < b ∨ b + 2*scale < virtuality S) :
    ∃ F : Frame (complexKernel (reflectionMatrix W)),
      (∀ a, |F.gain a| ≤ 1) ∧
      (∀ a x, F.analyze a x = star (F.synth x a) * (uniformSiteWeight X x : ℂ)) ∧
      (∀ x₀ a c d, F.fusion a c d = measuredSharedFusion F (uniformSiteWeight X)
        uniform_positive x₀ a c d) ∧
      (∀ a, SpeciesTree.observe (F.speciesData b scale virtuality external) Finset.univ 0 a =
        ∑ T ∈ trees Finset.univ, (F.analyze *ᵥ siteDiagram
          (fun S => (kinetic (complexKernel (reflectionMatrix W)) b scale (virtuality S))⁻¹)
            external T 0) a) := by
  obtain ⟨F, hF, hread⟩ := reversible_frame_with_measured_fusion (reflectionMatrix W)
    (uniformSiteWeight X) uniform_positive (reflection_detailed_balance W)
  have hg := F.stochastic_gain_abs_le_one (reflectionMatrix W) W.kernel_nonneg W.kernel_row_sum
  refine ⟨F, hg, hF, ?_, ?_⟩
  · intro x₀ a c d
    simpa only [uniform_total, Complex.ofReal_one, one_mul] using hread x₀ a c d
  · intro a
    apply observe_eq_site_resolvent
    intro S hN hP hI j
    exact F.denominator_ne_outside_band hg b scale (virtuality S) hs (hout S hN hP hI) j

/-- The actual E6 × A2 supported E8 transition matrix on 240 roots. -/
abbrev scatteringMatrix (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i) :
    Matrix Root Root ℝ :=
  reflectionMatrix (subsystemWalk rate pos)

theorem subsystem_zero_across_components (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i)
    {x y : Root} (hne : component x ≠ component y) :
    scatteringMatrix rate pos x y = 0 := by
  let W := subsystemWalk rate pos
  change W.kernel x y = 0
  apply le_antisymm _ (W.kernel_nonneg x y)
  apply le_of_not_gt
  intro hp
  exact hne ((subsystem_communicates_iff rate pos x y).1
    ((W.communicates_iff_reaches _ _).2 (W.reaches_append (W.reaches_self x) hp)))

theorem subsystem_step_zero_across_components (rate : Generator → ℝ)
    (pos : ∀ i, 0 < rate i) (n : ℕ) {x y : Root} (hne : component x ≠ component y) :
    (subsystemWalk rate pos).stepProb n x y = 0 := by
  let W := subsystemWalk rate pos
  apply le_antisymm _ (W.stepProb_nonneg n x y)
  exact le_of_not_gt fun hp => hne ((subsystem_communicates_iff rate pos x y).1
    ((W.communicates_iff_reaches _ _).2 ⟨n,hp⟩))

/-- The same E8 kernel has a measured fusion tensor. The shared-site
measurement is the independent calibrated refresh probe supplied by Sites. -/
theorem e8_scattering_frame (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i) :
    ∃ F : Frame (complexKernel (scatteringMatrix rate pos)),
      (∀ a, |F.gain a| ≤ 1) ∧
      (∀ a x, F.analyze a x = star (F.synth x a) * (uniformSiteWeight Root x : ℂ)) ∧
      ∀ x₀ a c d, F.fusion a c d = measuredSharedFusion F (uniformSiteWeight Root)
        uniform_positive x₀ a c d := by
  let W := subsystemWalk rate pos
  obtain ⟨F, hF, hread⟩ := reversible_frame_with_measured_fusion (reflectionMatrix W)
    (uniformSiteWeight Root) uniform_positive (reflection_detailed_balance W)
  exact ⟨F, F.stochastic_gain_abs_le_one (reflectionMatrix W) W.kernel_nonneg W.kernel_row_sum, hF,
    fun x₀ a c d => by
      simpa only [uniform_total, Complex.ofReal_one, one_mul] using hread x₀ a c d⟩

set_option maxRecDepth 5000 in
/-- Specialization of the all-multiplicity phase theorem to the genuine
E8 reflection kernel with its four E6 × A2 classes. -/
theorem e8_planar_off_band (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i)
    {m : ℕ} (b scale : ℝ) (hs : 0 ≤ scale) (virtuality : Finset (Fin m) → ℝ)
    (external : ℕ → Root → ℂ)
    (hout : ∀ S, S.Nonempty → S ≠ Finset.univ → WordGeometry.Interval S →
      virtuality S < b ∨ b + 2*scale < virtuality S) :
    ∃ F : Frame (complexKernel (scatteringMatrix rate pos)),
      (∀ x₀ a c d, F.fusion a c d = measuredSharedFusion F (uniformSiteWeight Root)
        uniform_positive x₀ a c d) ∧
      (∀ a, SpeciesTree.observe (F.speciesData b scale virtuality external) Finset.univ 0 a =
        ∑ T ∈ trees Finset.univ, (F.analyze *ᵥ siteDiagram
          (fun S => (kinetic (complexKernel (scatteringMatrix rate pos)) b scale (virtuality S))⁻¹)
            external T 0) a) := by
  obtain ⟨F, hg, _, hread⟩ := e8_scattering_frame rate pos
  refine ⟨F, hread, fun a => ?_⟩
  apply observe_eq_site_resolvent
  intro S hN hP hI j
  exact F.denominator_ne_outside_band hg b scale (virtuality S) hs (hout S hN hP hI) j


/-- The unit wave confined to a particular recurrent component. -/
def componentIndicator (c : Fin 4) (x : Root) : ℂ :=
  if component x = c then 1 else 0

set_option maxRecDepth 5000 in
/-- Distinct closed components support gain-one waves with identical
denominator mass. Thus the mass value cannot identify the support. -/
theorem componentIndicator_gain_one (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i)
    (c : Fin 4) :
    complexKernel (scatteringMatrix rate pos) *ᵥ componentIndicator c = componentIndicator c := by
  funext x
  change (∑ y, ((subsystemWalk rate pos).kernel x y : ℂ) * componentIndicator c y) =
    componentIndicator c x
  by_cases hx : component x = c
  · calc
      _ = ∑ y, ((subsystemWalk rate pos).kernel x y : ℂ) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : component y = c
        · simp [componentIndicator, hy]
        · have hz : (subsystemWalk rate pos).kernel x y = 0 :=
            subsystem_zero_across_components rate pos (fun h => hy (h.symm.trans hx))
          simp [hz]
      _ = _ := by
        rw [← Complex.ofReal_sum, (subsystemWalk rate pos).kernel_row_sum]
        simp [componentIndicator, hx]
  · rw [componentIndicator, if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : component y = c
    · have hz : (subsystemWalk rate pos).kernel x y = 0 :=
        subsystem_zero_across_components rate pos (fun h => hx (h.trans hy))
      simp [hz]
    · simp [componentIndicator, hy]

/-- A mixture can be an equally legitimate gain-one wave and have support
in two distinct root components. This is a statement in site coordinates. -/
theorem mixed_component_gain_one (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i)
    (c d : Fin 4) :
    complexKernel (scatteringMatrix rate pos) *ᵥ (componentIndicator c + componentIndicator d) =
      componentIndicator c + componentIndicator d := by
  rw [mulVec_add, componentIndicator_gain_one, componentIndicator_gain_one]

/-- Including the ambient generators really destroys the subsystem
selection rule. Here the seventh ambient simple reflection crosses from
a gauge component into a matter component in one positive-probability step. -/
theorem ambient_leaks_between_components (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i) :
    component (1 : Root) ≠ component (2 : Root) ∧
      0 < (ambientWalk rate pos).kernel 1 2 := by
  refine ⟨by decide, ((ambientWalk rate pos).kernel_pos_iff 1 2).2 ⟨6,pos 6,?_⟩⟩
  change ambientAction 6 1 = 2
  decide


/-- The recurrent-component block structure is a property of the actual
site matrix, irrespective of which spectral frame is used for amplitudes. -/
theorem subsystem_blocks (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i) :
    Blocks component (complexKernel (scatteringMatrix rate pos)) := by
  intro x y hxy
  change (scatteringMatrix rate pos x y : ℂ) = 0
  rw [subsystem_zero_across_components rate pos hxy, Complex.ofReal_zero]

theorem componentIndicator_supported (c : Fin 4) :
    Supported component c (componentIndicator c) := by
  intro x hx
  simp [componentIndicator, hx]

/-- With only E6 × A2 generators active, two incoming waves confined to
different recurrent components have zero full planar amplitude, in any
spectral frame and for any outgoing modal label. -/
theorem e8_mixed_component_observe_zero (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i)
    (F : Frame (complexKernel (scatteringMatrix rate pos))) {m : ℕ}
    (b scale : ℝ) (hs : 0 ≤ scale) (X : Finset (Fin m) → ℝ) (external : ℕ → Root → ℂ)
    (hout : ∀ S, S.Nonempty → S ≠ Finset.univ → WordGeometry.Interval S →
      X S < b ∨ b + 2*scale < X S)
    {u v : ℕ} (hu : u < m+1) (hv : v < m+1) {c d : Fin 4} (hne : c ≠ d)
    (hc : Supported component c (external u)) (hd : Supported component d (external v)) (a : Root) :
    SpeciesTree.observe (F.speciesData b scale X external) Finset.univ 0 a = 0 := by
  let W := subsystemWalk rate pos
  have hg := F.stochastic_gain_abs_le_one (scatteringMatrix rate pos) W.kernel_nonneg W.kernel_row_sum
  apply mixed_sector_observe_zero F component (subsystem_blocks rate pos) b scale X external
    _ hu hv hne hc hd a
  intro S hN hP hI j
  exact F.denominator_ne_outside_band hg b scale (X S) hs (hout S hN hP hI) j

/-- Exact specialization to the 48 E8 spin-branch roots for one hand:
the colour/weak root words act within each of three fixed families. -/
abbrev lockedScatteringMatrix (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    Matrix (SpinWithFamily hand) (SpinWithFamily hand) ℝ :=
  reflectionMatrix (familyLocked hand rate pos)

theorem locked_blocks (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    Blocks (spinWithFamilyLabel hand) (complexKernel (lockedScatteringMatrix hand rate pos)) := by
  intro x y hxy
  let W := familyLocked hand rate pos
  have hz : W.kernel x y = 0 := by
    apply le_antisymm _ (W.kernel_nonneg x y)
    apply le_of_not_gt
    intro hp
    exact hxy ((locked_communicates_iff hand rate pos x y).1
      ((W.communicates_iff_reaches _ _).2 (W.reaches_append (W.reaches_self x) hp)))
  change (W.kernel x y : ℂ) = 0
  rw [hz, Complex.ofReal_zero]

/-- Family-locked colour/weak dynamics give zero mixed-support amplitudes
between different family/multiplet pairs. This statement concerns site
preparations in those supports, not representation or spectral labels. -/
theorem e8_locked_mixed_observe_zero (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (F : Frame (complexKernel (lockedScatteringMatrix hand rate pos))) {m : ℕ}
    (b scale : ℝ) (hs : 0 ≤ scale) (X : Finset (Fin m) → ℝ)
    (external : ℕ → SpinWithFamily hand → ℂ)
    (hout : ∀ S, S.Nonempty → S ≠ Finset.univ → WordGeometry.Interval S →
      X S < b ∨ b + 2*scale < X S)
    {u v : ℕ} (hu : u < m+1) (hv : v < m+1)
    {c d : ParticleD5.Matter × Fin 3} (hne : c ≠ d)
    (hc : Supported (spinWithFamilyLabel hand) c (external u))
    (hd : Supported (spinWithFamilyLabel hand) d (external v)) (a : SpinWithFamily hand) :
    SpeciesTree.observe (F.speciesData b scale X external) Finset.univ 0 a = 0 := by
  let W := familyLocked hand rate pos
  have hg := F.stochastic_gain_abs_le_one (lockedScatteringMatrix hand rate pos)
    W.kernel_nonneg W.kernel_row_sum
  apply mixed_sector_observe_zero F _ (locked_blocks hand rate pos) b scale X external
    _ hu hv hne hc hd a
  intro S hN hP hI j
  exact F.denominator_ne_outside_band hg b scale (X S) hs (hout S hN hP hI) j

end
end MarkovScattering.ParticleFamily.E8
