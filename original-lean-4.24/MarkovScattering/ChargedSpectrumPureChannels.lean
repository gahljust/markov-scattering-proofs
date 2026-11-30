import MarkovScattering.ChargedSpectrumSites
import MarkovScattering.ChargedSpectrumWalkGeometry

/-! Scalar positive geometry for pure consecutive channels in a finite site
model. The purity condition is an eigenfunction condition on actual site
products and is independent of the choice of basis in a degenerate space. -/

namespace MarkovScattering.ChargedSpectrum.Sites
noncomputable section
open Matrix WordPlanarTrees WordGeometry
open ChargedSpectrum.Walk (span span_mem span_card span_left span_right first first_span span_full)

variable {A : Type*} [Fintype A] [DecidableEq A] {P : Matrix A A ℂ} {m : ℕ}

/-- Pointwise product of a consecutive block of incoming waves. -/
def blockWave (external : ℕ → A → ℂ) (i n : ℕ) : A → ℂ :=
  ∏ j ∈ Finset.range n, external (i+j)

omit [Fintype A] [DecidableEq A] in
theorem blockWave_add (external : ℕ → A → ℂ) (i l r : ℕ) :
    blockWave external i (l+r) = blockWave external i l * blockWave external (i+l) r := by
  simp only [blockWave, Finset.prod_range_add, Nat.add_assoc]

omit [Fintype A] [DecidableEq A] in
private theorem blockWave_one (external : ℕ → A → ℂ) (i : ℕ) :
    blockWave external i 1 = external i := by simp [blockWave]

private theorem span_is_interval (i e : ℕ) : Interval (span m i e) := by
  intro a ha b hb x hx hy
  obtain ⟨ha,_⟩ := span_mem.mp ha
  obtain ⟨_,hb⟩ := span_mem.mp hb
  exact span_mem.mpr ⟨ha.trans hx, lt_of_le_of_lt hy hb⟩

/-- Each proper internal consecutive product is in a single gain space.
The zero product is permitted. The final root product is not constrained. -/
def PureChannels (P : Matrix A A ℂ) (gain : Finset (Fin m) → ℝ)
    (external : ℕ → A → ℂ) : Prop :=
  ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ → Interval S →
    P *ᵥ blockWave external (first S) (S.card+1) =
      (gain S : ℂ) • blockWave external (first S) (S.card+1)

/-- The scalar denominator for a pure internal channel. -/
def pureChannel (b scale : ℝ) (X gain : Finset (Fin m) → ℝ) (S : Finset (Fin m)) : ℝ :=
  X S - (b + scale*(1-gain S))

/-- The frame Green operator acts by the claimed scalar on an entire
eigenspace, including when the vector is zero. -/
theorem Frame.green_on_eigenwave (F : Frame P) (b scale s ev : ℝ) (v : A → ℂ)
    (hv : P *ᵥ v = (ev : ℂ) • v) :
    F.green b scale s *ᵥ v =
      (((s-(b+scale*(1-ev)) : ℝ) : ℂ)⁻¹) • v := by
  let u := F.analyze *ᵥ v
  let D := diagonal (fun a => (F.gain a : ℂ))
  let E := diagonal (fun a => (F.denominator b scale s a)⁻¹)
  let d : ℂ := (((s-(b+scale*(1-ev)) : ℝ) : ℂ)⁻¹)
  have hAP : F.analyze * P = D * F.analyze := by
    calc
      _ = F.analyze * (F.synth * D * F.analyze) := congrArg (fun Q => F.analyze * Q) F.kernel_eq
      _ = (F.analyze * F.synth) * D * F.analyze := by simp only [mul_assoc]
      _ = _ := by rw [F.analyze_synth, one_mul]
  have hu : D *ᵥ u = (ev : ℂ) • u := by
    dsimp only [u]
    rw [mulVec_mulVec, ← hAP, ← mulVec_mulVec, hv, mulVec_smul]
  have hE : E *ᵥ u = d • u := by
    funext a
    have h := congrFun hu a
    change (diagonal (fun a => (F.gain a : ℂ)) *ᵥ u) a = ((ev : ℂ) • u) a at h
    rw [mulVec_diagonal] at h
    change (F.gain a : ℂ) * u a = (ev : ℂ) * u a at h
    change (diagonal (fun a => (F.denominator b scale s a)⁻¹) *ᵥ u) a = (d • u) a
    rw [mulVec_diagonal]
    change (F.denominator b scale s a)⁻¹ * u a = d*u a
    by_cases hz : u a = 0
    · simp [hz]
    · have he : F.gain a = ev := by
        exact_mod_cast (mul_right_cancel₀ hz h)
      simp [Frame.denominator, Frame.mass, he, d]
  change (F.synth * E * F.analyze) *ᵥ v = d • v
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  change F.synth *ᵥ (E *ᵥ u) = _
  rw [hE, mulVec_smul]
  dsimp only [u]
  rw [mulVec_mulVec, F.synth_analyze, one_mulVec]

private theorem ordered_pure_weights (F : Frame P) (b scale : ℝ)
    (X gain : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ) (pure : PureChannels P gain external)
    (T : Tree m) {i e : ℕ} (he : e ≤ m) (h : OrderedOn T (span m i e)) :
    let D := fun S => (pureChannel b scale X gain S : ℂ)
    let R := fun S => F.green b scale (X S)
    siteDiagram R external T i = diagramWeight D T • blockWave external i T.tips ∧
    (span m i e ≠ Finset.univ →
      siteBranch R external T i = branchWeight D T • blockWave external i T.tips) := by
  let D := fun S => (pureChannel b scale X gain S : ℂ)
  let R := fun S => F.green b scale (X S)
  induction T generalizing i e with
  | tip =>
    simp [siteDiagram, siteBranch, diagramWeight, branchWeight, Tree.tips, blockWave_one]
  | node j L B hl hr =>
    have hgap := h.gaps
    have hcnt := h.junctions
    obtain ⟨hj,hL,hB⟩ := h
    have hjv := span_mem.mp hj
    have hLp := (Finset.ssubset_iff_subset_ne.mp
      (Finset.ssubset_of_ssubset_of_subset (left_ssubset hj) (Finset.subset_univ _))).2
    have hBp := (Finset.ssubset_iff_subset_ne.mp
      (Finset.ssubset_of_ssubset_of_subset (right_ssubset hj) (Finset.subset_univ _))).2
    rw [span_left hj] at hL hLp
    rw [span_right hj] at hB hBp
    have hsplit : i+L.tips = j.val+1 := by
      rw [L.tips_eq,hL.junctions,span_card j.isLt.le]
      omega
    have l := (hl j.isLt.le hL).2 hLp
    have r := (hr he hB).2 hBp
    change siteBranch R external L i = branchWeight D L • blockWave external i L.tips at l
    change siteBranch R external B (j.val+1) =
      branchWeight D B • blockWave external (j.val+1) B.tips at r
    have hd : siteDiagram R external (.node j L B) i =
        diagramWeight D (.node j L B) • blockWave external i (WordPlanarTrees.Tree.node j L B).tips := by
      simp only [siteDiagram, diagramWeight, Tree.tips, blockWave_add, hsplit, l, r]
      funext x
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ac_rfl
    refine ⟨hd, fun hp => ?_⟩
    let S := span m i e
    have hfirst := first_span (lt_of_le_of_lt hjv.1 hjv.2) he
    have htips : (.node j L B : Tree m).tips = S.card+1 := by
      rw [Tree.tips_eq, hcnt]
    have hv := pure S ⟨j,hj⟩ hp (span_is_interval i e)
    rw [hfirst, ← htips] at hv
    change F.green b scale (X (.node j L B : Tree m).gaps) *ᵥ
      siteDiagram R external (.node j L B) i = _
    rw [hd, hgap, mulVec_smul, Frame.green_on_eigenwave F b scale _ (gain S) _ hv]
    simp only [diagramWeight, branchWeight, hgap, smul_smul]
    change (branchWeight D L * branchWeight D B * (D S)⁻¹) •
        blockWave external i (WordPlanarTrees.Tree.node j L B).tips =
      ((D S)⁻¹ * branchWeight D L * branchWeight D B) •
        blockWave external i (WordPlanarTrees.Tree.node j L B).tips
    rw [mul_comm (branchWeight D L * branchWeight D B), ← mul_assoc]

/-- The phase-observed amplitude is the scalar planar sum times the
outgoing overlap of the full input product. Individual named modes
need not be chosen inside the internal eigenspaces. -/
theorem observe_eq_pure_amplitude (F : Frame P) (b scale : ℝ)
    (X gain : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ)
    (pure : PureChannels P gain external) (a : A) :
    SpeciesTree.observe (F.speciesData b scale X external) Finset.univ 0 a =
      ((F.analyze *ᵥ blockWave external 0 (m+1)) a) *
      amplitude (fun S => (pureChannel b scale X gain S : ℂ)) Finset.univ := by
  rw [SpeciesTree.observe_eq_treeSum, SpeciesTree.treeSum, amplitude, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have h := (mem_trees T _).1 hT
  have htips : T.tips = m+1 := by
    rw [T.tips_eq, h.junctions, Finset.card_univ, Fintype.card_fin]
  have hd := (ordered_pure_weights F b scale X gain external pure T (le_refl m)
    (span_full m ▸ h)).1
  rw [(tree_in_site_basis F b scale X external T 0).1]
  change (F.analyze *ᵥ siteDiagram (fun S => F.green b scale (X S)) external T 0) a = _
  rw [hd, htips, mulVec_smul]
  exact mul_comm _ _


/-- In the positive interval geometry the ordinary first return supplies the
scalar factor. No division by the outgoing overlap is needed, so the identity
also holds for a forbidden outgoing state or a vanishing total product. -/
theorem pure_amplitude_eq_first_return (F : Frame P) (hm : 2 ≤ m) (b scale : ℝ)
    (X gain : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ)
    (pure : PureChannels P gain external)
    (root : pureChannel b scale X gain Finset.univ = 0)
    (hc : ∀ S ∈ intervalTerms Finset.univ, 0 < Intervals.coefficient (pureChannel b scale X gain) S)
    (hp : ∀ S, S.Nonempty → S ≠ Finset.univ → Interval S → 0 < pureChannel b scale X gain S)
    (a : A) :
    let D := pureChannel b scale X gain
    let overlap := (F.analyze *ᵥ blockWave external 0 (m+1)) a
    ((planarReturn hm (Intervals.coefficient D) (Intervals.adjacent D) hc
        (Intervals.closing (by omega) D root)
        (fun S hn hpr hi => (Intervals.recovers D hn hi) ▸ hp S hn hpr hi) : ℝ) : ℂ) *
      overlap =
      overlap + ((WordGeometry.scale (Intervals.coefficient D) : ℝ) : ℂ)^(m-1) *
        SpeciesTree.observe (F.speciesData b scale X external) Finset.univ 0 a := by
  dsimp only
  rw [Intervals.return_from_channels hm _ root hc hp, observe_eq_pure_amplitude F b scale X gain external pure,
    SpeciesTree.scalar_amplitude_cast]
  push_cast
  ring

/-- A spectral frame and pure internal products give exactly the ordinary
off-pole site resolvent calculation wherever the full resolvents exist. -/
theorem site_resolvent_eq_pure_amplitude (F : Frame P) (b scale : ℝ)
    (X gain : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ)
    (pure : PureChannels P gain external)
    (away : ∀ S, S.Nonempty → S ≠ Finset.univ → Interval S →
      ∀ a, F.denominator b scale (X S) a ≠ 0) (a : A) :
    (∑ T ∈ trees Finset.univ, (F.analyze *ᵥ siteDiagram
      (fun S => (kinetic P b scale (X S))⁻¹) external T 0) a) =
      ((F.analyze *ᵥ blockWave external 0 (m+1)) a) *
        amplitude (fun S => (pureChannel b scale X gain S : ℂ)) Finset.univ :=
  (observe_eq_site_resolvent F b scale X external away a).symm.trans
    (observe_eq_pure_amplitude F b scale X gain external pure a)

end
end MarkovScattering.ChargedSpectrum.Sites
