import MarkovScattering.ChargedSpectrumWalkTrees
import MarkovScattering.ChargedSpectrumIntervals
import MarkovScattering.SpeciesTreeScalar

/-! Comparing two experiments on a charged planar tree. One resolves
species by a phase reading. The other uses the ordinary scalar first
return of the inferred interval geometry. -/

namespace MarkovScattering.ChargedSpectrum.Walk
noncomputable section
open WordPlanarTrees WordGeometry
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq (Mode G)] {m : ℕ}

def span (m i e : ℕ) := Finset.univ.filter fun j : Fin m => i ≤ j.val ∧ j.val < e

theorem span_mem {i e : ℕ} {j : Fin m} : j ∈ span m i e ↔ i ≤ j.val ∧ j.val < e := by
  simp [span]

theorem span_card {i e : ℕ} (he : e ≤ m) : (span m i e).card = e-i := by
  have maps : (span m i e).map Fin.valEmbedding = Finset.Ico i e := by
    ext k
    constructor
    · intro hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
      exact Finset.mem_Ico.mpr (span_mem.mp hj)
    · intro hk
      obtain ⟨hi,hl⟩ := Finset.mem_Ico.mp hk
      exact Finset.mem_map.mpr ⟨⟨k,lt_of_lt_of_le hl he⟩,span_mem.mpr ⟨hi,hl⟩,rfl⟩
  rw [← Finset.card_map (f := Fin.valEmbedding),maps,Nat.card_Ico]

theorem span_left {i e : ℕ} {j : Fin m} (hj : j ∈ span m i e) :
    left (span m i e) j = span m i j.val := by
  obtain ⟨_,hje⟩ := span_mem.mp hj
  ext k
  simp only [left,Finset.mem_filter,span_mem,Fin.lt_def]
  omega

theorem span_right {i e : ℕ} {j : Fin m} (hj : j ∈ span m i e) :
    right (span m i e) j = span m (j.val+1) e := by
  obtain ⟨hij,_⟩ := span_mem.mp hj
  ext k
  simp only [right,Finset.mem_filter,span_mem,Fin.lt_def]
  omega

/-- A nonempty interval of gaps begins at the leaf with the same zero-based index. -/
def first (S : Finset (Fin m)) : ℕ := if hn : S.Nonempty then (S.min' hn).val else 0

theorem first_span {i e : ℕ} (hi : i < e) (he : e ≤ m) :
    first (span m i e) = i := by
  let a : Fin m := ⟨i,lt_of_lt_of_le hi he⟩
  have ha : a ∈ span m i e := span_mem.mpr ⟨le_rfl,hi⟩
  have hn : (span m i e).Nonempty := ⟨a,ha⟩
  rw [first,dif_pos hn]
  exact le_antisymm (show ((span m i e).min' hn).val ≤ a.val from Finset.min'_le _ a ha)
    (span_mem.mp (Finset.min'_mem _ hn)).1

/-- Numerical inverse propagator of each consecutive block, including its
conserved Fourier species inferred from the external preparation. -/
def channel (offset scale : ℝ) (p : G → ℝ) (q : ℕ → Mode G) (X : Finset (Fin m) → ℝ)
    (S : Finset (Fin m)) : ℝ :=
  X S - massSquared offset scale p (block q (first S) (S.card+1))

omit [DecidableEq (Mode G)] in
private theorem ordered_weights (offset scale : ℝ) (p : G → ℝ) (q : ℕ → Mode G)
    (X : Finset (Fin m) → ℝ) (T : Tree m) {i e : ℕ} (he : e ≤ m) (h : OrderedOn T (span m i e)) :
    let D := fun S => ((channel offset scale p q X S : ℝ) : ℂ)
    routedDiagram offset scale p q X T i = diagramWeight D T ∧
      routedBranch offset scale p q X T i = branchWeight D T := by
  induction T generalizing i e with
  | tip => exact ⟨rfl,rfl⟩
  | node j L R hl hr =>
    obtain ⟨hj,hL,hR⟩ := h
    have hjv := span_mem.mp hj
    rw [span_left hj] at hL
    rw [span_right hj] at hR
    have leftSize : i+L.tips=j.val+1 := by
      rw [L.tips_eq,hL.junctions,span_card j.isLt.le]
      omega
    have hnode : OrderedOn (.node j L R) (span m i e) :=
      ⟨hj,span_left hj ▸ hL,span_right hj ▸ hR⟩
    have tips : L.tips+R.tips=(span m i e).card+1 := by
      exact (WordPlanarTrees.Tree.tips_eq (.node j L R)).trans (congrArg (·+1) hnode.junctions)
    have l := (hl j.isLt.le hL).2
    have r := (hr he hR).2
    dsimp only
    simp only [routedDiagram,routedBranch,branchWeight,diagramWeight,leftSize,l,r,
      hnode.gaps,channel,tips,first_span (lt_of_le_of_lt hjv.1 hjv.2) he,and_self]

theorem span_full (m : ℕ) : span m 0 m = Finset.univ := by
  ext j
  simp [span_mem,j.isLt]

/-- At any multiplicity the two ways of calculating the full charged
experiment agree. The scalar function on the right is the ordinary sum of
planar trees with a species-dependent mass on each proper internal interval. -/
theorem observe_eq_charged_amplitude (offset scale : ℝ) (p : G → ℝ) (q : ℕ → Mode G)
    (X : Finset (Fin m) → ℝ) (a : Mode G) :
    SpeciesTree.observe (localData offset scale p q X) Finset.univ 0 a =
      if a = block q 0 (m+1) then amplitude (fun S => ((channel offset scale p q X S : ℝ) : ℂ)) Finset.univ
      else 0 := by
  rw [observe_routes]
  simp only [Finset.card_univ,Fintype.card_fin]
  split_ifs
  · apply Finset.sum_congr rfl
    intro T hT
    exact (ordered_weights offset scale p q X T (show m ≤ m from le_rfl)
      (span_full m ▸ (mem_trees T _).mp hT)).1
  · rfl

/-- Within the positive interior the species experiment is measured by the
ordinary first-return time on an affine section of the stochastic polytope. -/
theorem observe_eq_charged_return (hm : 2 ≤ m) (offset scale : ℝ)
    (p : G → ℝ) (q : ℕ → Mode G) (X : Finset (Fin m) → ℝ)
    (root : channel offset scale p q X Finset.univ = 0)
    (hc : ∀ S ∈ intervalTerms Finset.univ, 0 < Intervals.coefficient (channel offset scale p q X) S)
    (hp : ∀ S, S.Nonempty → S ≠ Finset.univ → Interval S → 0 < channel offset scale p q X S) :
    let D := channel offset scale p q X
    ((planarReturn hm (Intervals.coefficient D) (Intervals.adjacent D) hc
        (Intervals.closing (by omega) D root)
        (fun S hn hpr hi => (Intervals.recovers D hn hi) ▸ hp S hn hpr hi) : ℝ) : ℂ) =
      1 + ((WordGeometry.scale (Intervals.coefficient D) : ℝ) : ℂ)^(m-1) *
        SpeciesTree.observe (localData offset scale p q X) Finset.univ 0 (block q 0 (m+1)) := by
  have hr := Intervals.return_from_channels hm _ root hc hp
  dsimp only
  rw [hr,observe_eq_charged_amplitude,if_pos rfl,SpeciesTree.scalar_amplitude_cast,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow]

end
end MarkovScattering.ChargedSpectrum.Walk
