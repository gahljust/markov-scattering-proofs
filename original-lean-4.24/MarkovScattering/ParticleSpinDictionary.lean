import MarkovScattering.ParticleBosonD5
import MarkovScattering.ParticleStochasticDet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For the restricted walk with holding, the determinant-spin rule cannot read
both vector-orbit types as scalars at any common choice of strictly positive
Levi rates. This uses the actual weak doublet and colour triplet kernels.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5.Boson

private def vectorSigns (sign : Bool) (p : Fin 5) : Cartesian :=
  fun j => if j = p then (if sign then .plus else .minus) else .zero

private theorem vectorSigns_support : ∀ (s : Bool) (p : Fin 5),
    supportSize (vectorSigns s p) = 1 := by decide

def vectorAt (s : Bool) (p : Fin 5) : VectorWeight :=
  ⟨vectorSigns s p, vectorSigns_support s p⟩

private theorem vectorAt_inj : ∀ (s : Bool) (p q : Fin 5), vectorAt s p = vectorAt s q ↔ p = q := by
  decide

private theorem vectorAt_reflect : ∀ (s : Bool) (p : Fin 5) (i : Fin 4),
    reflect i (vectorAt s p) = vectorAt s (portSwap i p) := by
  decide

def reflectOrHold (i : Option (Fin 4)) : Equiv.Perm VectorWeight :=
  i.elim (Equiv.refl _) reflection

def rateOrHold (rate : Fin 4 → ℝ) (hold : ℝ) (i : Option (Fin 4)) : ℝ :=
  i.elim hold rate

noncomputable def vectorWalkWithHold (rate : Fin 4 → ℝ) (hold : ℝ)
    (positive : ∀ i, 0 < rate i) (hold_nonneg : 0 ≤ hold) :
    ParticleWalk.Walk VectorWeight (Option (Fin 4)) where
  reflection := reflectOrHold
  involutive := fun i x => by
    cases i with
    | none => rfl
    | some i => exact (walk 1 rate positive).involutive i x
  rate := rateOrHold rate hold
  nonneg := fun i => by
    cases i with
    | none => exact hold_nonneg
    | some i => exact (positive i).le
  total_pos := by
    rw [Fintype.sum_option]
    exact add_pos_of_nonneg_of_pos hold_nonneg (Finset.sum_pos (fun i _ => positive i) Finset.univ_nonempty)

private theorem holding_group (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ i, 0 < r i)
    (hn : 0 ≤ h) : (vectorWalkWithHold r h pos hn).group = (walk 1 r pos).group := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    rintro _ ⟨i, _, rfl⟩
    cases i with
    | none => exact Subgroup.one_mem _
    | some i => exact Subgroup.subset_closure ⟨i, pos i, rfl⟩
  · apply (Subgroup.closure_le _).2
    rintro _ ⟨i, _, rfl⟩
    exact Subgroup.subset_closure ⟨some i, pos i, rfl⟩

theorem vector_withHold_communicates_iff (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ i, 0 < r i)
    (hn : 0 ≤ h) (x y : VectorWeight) :
    (vectorWalkWithHold r h pos hn).Communicates x y ↔ vectorSector x = vectorSector y := by
  rw [(vectorWalkWithHold r h pos hn).communicates_iff_orbit, ← vector_communicates_iff_sector r pos,
    (walk 1 r pos).communicates_iff_orbit]
  unfold ParticleWalk.Walk.Orbit
  rw [holding_group]

def totalWeight (rate : Fin 4 → ℝ) (hold : ℝ) : ℝ :=
  hold + rate 0 + rate 1 + rate 2 + rate 3

private theorem sum_rate (rate : Fin 4 → ℝ) (hold : ℝ) :
    ∑ i, rateOrHold rate hold i = totalWeight rate hold := by
  rw [Fintype.sum_option]
  simp [rateOrHold, totalWeight, Fin.sum_univ_succ]
  ring

private theorem vector_kernel_on_coords (r : Fin 4 → ℝ) (h : ℝ)
    (pos : ∀ k, 0 < r k) (hn : 0 ≤ h) (s : Bool) (p q : Fin 5) :
    (vectorWalkWithHold r h pos hn).kernel (vectorAt s p) (vectorAt s q) =
      ((if p = q then h else 0) + ∑ i, if portSwap i p = q then r i else 0) / totalWeight r h := by
  unfold ParticleWalk.Walk.kernel
  rw [Fintype.sum_option]
  change ((@ite ℝ (vectorAt s p = vectorAt s q) (Classical.propDecidable _) h 0) +
    ∑ i, @ite ℝ (reflect i (vectorAt s p) = vectorAt s q) (Classical.propDecidable _) (r i) 0) /
    (∑ i, rateOrHold r h i) = _
  simp only [vectorAt_reflect, vectorAt_inj, sum_rate]

def weakPortIndex (i : Fin 2) : Fin 5 := ![3, 4] i

def colourPortIndex (i : Fin 3) : Fin 5 := ![0, 1, 2] i

noncomputable def weakMatrix (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ k, 0 < r k)
    (hn : 0 ≤ h) (s : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (vectorWalkWithHold r h pos hn).kernel (vectorAt s (weakPortIndex i))
    (vectorAt s (weakPortIndex j))

noncomputable def colourMatrix (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ k, 0 < r k)
    (hn : 0 ≤ h) (s : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (vectorWalkWithHold r h pos hn).kernel (vectorAt s (colourPortIndex i))
    (vectorAt s (colourPortIndex j))

/-- The ports in the matrix index exactly one doublet or triplet class.
The sign selects the corresponding conjugate class. -/
theorem vector_weak_ports : ∀ (s : Bool) (x : VectorWeight),
    (∃ i, vectorAt s (weakPortIndex i) = x) ↔
      vectorSector x = (if s then .weakDoublet else .conjugateWeakDoublet) := by
  decide

theorem vector_colour_ports : ∀ (s : Bool) (x : VectorWeight),
    (∃ i, vectorAt s (colourPortIndex i) = x) ↔
      vectorSector x = (if s then .colourPartner else .conjugateColourPartner) := by
  decide

private theorem fin_two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private theorem fin_three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem fin_five_distinct :
    (0 : Fin 5) ≠ 1 ∧ (0 : Fin 5) ≠ 2 ∧ (0 : Fin 5) ≠ 3 ∧ (0 : Fin 5) ≠ 4 ∧
    (1 : Fin 5) ≠ 2 ∧ (1 : Fin 5) ≠ 3 ∧ (1 : Fin 5) ≠ 4 ∧
    (2 : Fin 5) ≠ 3 ∧ (2 : Fin 5) ≠ 4 ∧ (3 : Fin 5) ≠ 4 := by
  decide

private theorem fin_four_distinct :
    (0 : Fin 4) ≠ 1 ∧ (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 ∧
    (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3 := by
  decide

private theorem weakMatrix_eq (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ k, 0 < r k)
    (hn : 0 ≤ h) (s : Bool) :
    let l := totalWeight r h
    let a := h + r 0 + r 1 + r 2
    weakMatrix r h pos hn s = !![a / l, r 3 / l; r 3 / l, a / l] := by
  dsimp only
  ext i j
  change (vectorWalkWithHold r h pos hn).kernel (vectorAt s (weakPortIndex i))
    (vectorAt s (weakPortIndex j)) = _
  rw [vector_kernel_on_coords]
  rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl <;>
    simp [weakPortIndex, Fin.sum_univ_succ, portSwap, rootPorts, Equiv.swap_apply_def,
      fin_four_distinct, fin_five_distinct, eq_comm] <;> ring

private theorem colourMatrix_eq (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ k, 0 < r k)
    (hn : 0 ≤ h) (s : Bool) :
    let l := totalWeight r h
    let a := r 0
    let b := r 1
    let c := r 2
    let t := h + r 3
    colourMatrix r h pos hn s =
      !![(t + b) / l, a / l, c / l; a / l, (t + c) / l, b / l; c / l, b / l, (t + a) / l] := by
  dsimp only
  ext i j
  change (vectorWalkWithHold r h pos hn).kernel (vectorAt s (colourPortIndex i))
    (vectorAt s (colourPortIndex j)) = _
  rw [vector_kernel_on_coords]
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp [colourPortIndex, Fin.sum_univ_succ, portSwap, rootPorts, Equiv.swap_apply_def,
      fin_four_distinct, fin_five_distinct, eq_comm] <;> ring

private theorem totalWeight_pos (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ i, 0 < r i)
    (hn : 0 ≤ h) : 0 < totalWeight r h := by
  unfold totalWeight
  linarith [pos 0, pos 1, pos 2, pos 3]

/-- The weak doublet determinant vanishes precisely when the weak rate is
the sum of the colour rates and the holding weight. -/
theorem weakMatrix_det (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ k, 0 < r k) (hn : 0 ≤ h) (s : Bool) :
    (weakMatrix r h pos hn s).det = (h + r 0 + r 1 + r 2 - r 3) / totalWeight r h := by
  have hL := (totalWeight_pos r h pos hn).ne'
  rw [weakMatrix_eq, Matrix.det_fin_two_of]
  field_simp [hL]
  unfold totalWeight
  ring

theorem colourMatrix_det (r : Fin 4 → ℝ) (h : ℝ) (pos : ∀ k, 0 < r k) (hn : 0 ≤ h) (s : Bool) :
    let R := r 0 + r 1 + r 2
    let L := totalWeight r h
    (colourMatrix r h pos hn s).det =
      (L ^ 2 - 2 * R * L + 3 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) / L ^ 2 := by
  have hL := (totalWeight_pos r h pos hn).ne'
  dsimp only
  rw [colourMatrix_eq, Matrix.det_fin_three]
  simp
  field_simp [hL]
  unfold totalWeight
  ring

/-- Under the determinant dictionary, reading both vector-orbit types
as spin zero would require both determinants to vanish. At a doublet zero
the actual triplet determinant is strictly positive for every choice of
strictly positive Levi rates and nonnegative common holding weight. -/
theorem colourMatrix_det_pos_of_weakMatrix_det_zero (r : Fin 4 → ℝ) (h : ℝ)
    (pos : ∀ k, 0 < r k) (hn : 0 ≤ h) (sw sc : Bool)
    (weak_zero : (weakMatrix r h pos hn sw).det = 0) :
    0 < (colourMatrix r h pos hn sc).det := by
  have hL := totalWeight_pos r h pos hn
  rw [weakMatrix_det, div_eq_zero_iff] at weak_zero
  have he : r 3 = h + r 0 + r 1 + r 2 := by
    rcases weak_zero with hnum | hden
    · linarith
    · exact (hL.ne' hden).elim
  rw [colourMatrix_det]
  apply div_pos _ (sq_pos_of_pos hL)
  have heq : totalWeight r h ^ 2 - 2 * (r 0 + r 1 + r 2) * totalWeight r h +
      3 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) =
      4 * h * (h + r 0 + r 1 + r 2) + 3 * (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) := by
    unfold totalWeight
    rw [he]
    ring
  rw [heq]
  have h0 := pos 0
  have h1 := pos 1
  have h2 := pos 2
  positivity

theorem uniform_vector_determinants (s : Bool) :
    (weakMatrix (fun _ => 1) 0 (fun _ => zero_lt_one) (le_refl 0) s).det = 1 / 2 ∧
    (colourMatrix (fun _ => 1) 0 (fun _ => zero_lt_one) (le_refl 0) s).det = 1 / 16 := by
  rw [weakMatrix_det, colourMatrix_det]
  norm_num [totalWeight]

private theorem root_holds_and_moves : ∀ x : RootWeight, 1 < (rootSector x).size →
    (∃ i : Fin 4, reflect i x = x) ∧ (∃ i : Fin 4, reflect i x ≠ x) := by
  decide

/-- Every nonsingleton root class, including the gluon and charged weak
classes, has determinant magnitude below one at every strictly positive
choice of restricted Levi rates. -/
theorem root_multistate_not_spin_one (r : Fin 4 → ℝ) (pos : ∀ k, 0 < r k)
    (x : RootWeight) (multi : 1 < (rootSector x).size) :
    |((walk 2 r pos).classMatrix x).det| < 1 := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := root_holds_and_moves x multi
  let W := walk 2 r pos
  refine W.class_det_lt_one_of_hold_move (Ne.symm hj) ?_ ?_
  · exact (W.kernel_pos_iff _ _).2 ⟨i, pos i, hi⟩
  · exact (W.kernel_pos_iff _ _).2 ⟨j, pos j, rfl⟩

end MarkovScattering.ParticleD5.Boson
