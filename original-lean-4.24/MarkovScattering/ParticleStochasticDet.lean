import MarkovScattering.ParticleWalk
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
A determinant is bounded by the probability that independent row
selections form a permutation. This provides a strict bound whenever
two rows can select the same column.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleStochasticDet

variable {X : Type*} [Fintype X] [DecidableEq X]

private def selectionMass (P : Matrix X X ℝ) (f : X → X) : ℝ := ∏ x, P x (f x)

omit [DecidableEq X] in
private theorem selectionMass_nonneg (P : Matrix X X ℝ)
    (nonneg : ∀ x y, 0 ≤ P x y) (f : X → X) :
    0 ≤ selectionMass P f :=
  Finset.prod_nonneg fun x _ => nonneg x (f x)

private theorem selectionMass_sum (P : Matrix X X ℝ) (row : ∀ x, ∑ y, P x y = 1) :
    ∑ f : X → X, selectionMass P f = 1 := by
  rw [show (∑ f : X → X, selectionMass P f) = ∏ x, ∑ y, P x y from (Fintype.prod_sum P).symm]
  simp [row]

private theorem abs_det_le_perm_mass (P : Matrix X X ℝ) (nonneg : ∀ x y, 0 ≤ P x y) :
    |P.det| ≤ ∑ σ : Equiv.Perm X, selectionMass P σ := by
  rw [← Matrix.det_transpose P, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm X,
        |(((Equiv.Perm.sign σ : ℤ) : ℝ)) * ∏ x, P x (σ x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [abs_mul]
      change |((Equiv.Perm.sign σ : ℤ) : ℝ)| * |selectionMass P σ| = selectionMass P σ
      rw [abs_of_nonneg (selectionMass_nonneg P nonneg σ)]
      have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]

private def permAsFunction : Equiv.Perm X ↪ (X → X) :=
  ⟨fun σ => σ, fun _ _ h => Equiv.ext (congrFun h)⟩

/-- The absolute determinant of a finite row-stochastic matrix is at most one. -/
theorem abs_det_le_one (P : Matrix X X ℝ) (nonneg : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) : |P.det| ≤ 1 := by
  calc
    _ ≤ ∑ σ : Equiv.Perm X, selectionMass P σ := abs_det_le_perm_mass P nonneg
    _ = ∑ f ∈ Finset.univ.map permAsFunction, selectionMass P f := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ f : X → X, selectionMass P f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ =>
        selectionMass_nonneg P nonneg f
    _ = 1 := selectionMass_sum P row

omit [DecidableEq X] in
private theorem exists_row_selection (P : Matrix X X ℝ) (nonneg : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (x : X) : ∃ y, 0 < P x y := by
  obtain ⟨y, _, h⟩ := (Finset.sum_pos_iff_of_nonneg (fun y _ => nonneg x y)).1
    (by rw [row]; exact zero_lt_one)
  exact ⟨y, h⟩

/-- If two distinct rows put positive mass on a common column, the determinant
magnitude is strictly below one. -/
theorem abs_det_lt_one_of_overlap (P : Matrix X X ℝ) (nonneg : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) {i j y : X}
    (distinct : i ≠ j) (hi : 0 < P i y) (hj : 0 < P j y) : |P.det| < 1 := by
  classical
  choose choice hchoice using exists_row_selection P nonneg row
  let f (x : X) : X := if x = i ∨ x = j then y else choice x
  have hnot : ¬ Function.Injective f := by
    intro inj
    apply distinct
    exact inj (by simp [f])
  have hf : 0 < selectionMass P f := by
    apply Finset.prod_pos
    intro x _
    by_cases hib : x = i
    · simpa [f, hib] using hi
    by_cases hjb : x = j
    · simpa [f, hjb] using hj
    simpa [f, hib, hjb] using hchoice x
  have hsub : Finset.univ.map permAsFunction ⊆ (Finset.univ : Finset (X → X)).erase f := by
    intro g hg
    obtain ⟨σ, _, rfl⟩ := Finset.mem_map.1 hg
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    intro he
    apply hnot
    rw [← he]
    exact σ.injective
  calc
    _ ≤ ∑ σ : Equiv.Perm X, selectionMass P σ := abs_det_le_perm_mass P nonneg
    _ = ∑ g ∈ Finset.univ.map permAsFunction, selectionMass P g := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ g ∈ (Finset.univ : Finset (X → X)).erase f, selectionMass P g :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => selectionMass_nonneg P nonneg g
    _ < 1 := by
      have he := Finset.sum_erase_add (Finset.univ : Finset (X → X)) (selectionMass P)
        (Finset.mem_univ f)
      rw [selectionMass_sum P row] at he
      linarith

/-- Unit determinant magnitude forces a permutation kernel. The proof
uses only stochasticity and the independent-row selection bound. -/
theorem permutation_of_abs_det_eq_one (P : Matrix X X ℝ) (nonneg : ∀ x y, 0 ≤ P x y)
    (row : ∀ x, ∑ y, P x y = 1) (hdet : |P.det| = 1) :
    ∃ σ : Equiv.Perm X, ∀ x y, P x y = if σ x = y then 1 else 0 := by
  classical
  have exclusive {i j y : X} (hi : 0 < P i y) (hj : 0 < P j y) : i = j := by
    by_contra h
    exact (ne_of_lt (abs_det_lt_one_of_overlap P nonneg row h hi hj)) hdet
  choose f hf using exists_row_selection P nonneg row
  have inj : Function.Injective f := fun i j hij => exclusive (hij ▸ hf i) (hf j)
  have surj : Function.Surjective f := Finite.injective_iff_surjective.1 inj
  have off (i j : X) (hij : j ≠ f i) : P i j = 0 := by
    apply le_antisymm _ (nonneg i j)
    apply le_of_not_gt
    intro h
    obtain ⟨k, rfl⟩ := surj j
    exact hij (congrArg f (exclusive h (hf k)).symm)
  let σ : Equiv.Perm X := Equiv.ofBijective f ⟨inj, surj⟩
  refine ⟨σ, fun x y => ?_⟩
  change P x y = if f x = y then 1 else 0
  by_cases h : f x = y
  · subst y
    rw [if_pos rfl]
    rw [← row x]
    symm
    exact Finset.sum_eq_single _ (fun j _ hj => off x j hj) (fun hmem => (hmem (Finset.mem_univ _)).elim)
  · rw [if_neg h]
    exact off x y (Ne.symm h)

end MarkovScattering.ParticleStochasticDet

namespace MarkovScattering.ParticleWalk.Walk

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] (W : Walk X I)

/-- A closed communication class with the original transition probabilities. -/
noncomputable def classMatrix (x : X) : Matrix (W.orbitFinset x) (W.orbitFinset x) ℝ :=
  fun a b => W.kernel a.1 b.1

omit [DecidableEq X] in
theorem classMatrix_row_sum (x : X) (a : W.orbitFinset x) :
    ∑ b, W.classMatrix x a b = 1 := by
  unfold classMatrix
  rw [Finset.sum_coe_sort]
  exact W.orbit_row_sum ((W.mem_orbitFinset _ _).1 a.2)

/-- In a symmetric reflection walk, one state with both a hold and a move
is a certificate that its restricted class has determinant magnitude below one. -/
theorem class_det_lt_one_of_hold_move {x y : X} (different : x ≠ y)
    (holds : 0 < W.kernel x x) (moves : 0 < W.kernel x y) :
    |(W.classMatrix x).det| < 1 := by
  let a : W.orbitFinset x := ⟨x, (W.mem_orbitFinset _ _).2 (W.orbit_of_reaches (W.reaches_self x))⟩
  let b : W.orbitFinset x := ⟨y, (W.mem_orbitFinset _ _).2
    (W.orbit_of_reaches (W.reaches_append (W.reaches_self x) moves))⟩
  have hab : a ≠ b := fun h => different (congrArg Subtype.val h)
  have hba : 0 < W.classMatrix x b a := by
    change 0 < W.kernel y x
    rw [W.kernel_symm]
    exact moves
  exact ParticleStochasticDet.abs_det_lt_one_of_overlap (W.classMatrix x) (y := a)
    (fun u v => W.kernel_nonneg u.1 v.1) (W.classMatrix_row_sum x) hab holds hba

end MarkovScattering.ParticleWalk.Walk
