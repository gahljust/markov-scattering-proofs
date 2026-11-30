import MarkovScattering.ParticleFamilyE8Matter
import MarkovScattering.ParticleFamilyE8Branching
import Mathlib.Data.Matrix.Mul

/-! Ordered colour/weak generator insertions on the actual E8 spin roots.
The transfer is a calibrated representation factor, with optional diagonal
matter weights, and is identical in the three family copies. -/

namespace MarkovScattering.InteractionSymmetry.E8
open ParticleFamily.E8
open scoped BigOperators
noncomputable section

abbrev PhysicalSpin (hand : Bool) := PhysicalBranch hand 2

private def sectorLevi (hand : Bool) (i : Fin 4) (x : MatterSector hand) : MatterSector hand :=
  let r := fun j => sectorAction hand (d5Generator j)
  if i = 0 then r 4 x
  else if i = 1 then r 3 x
  else if i = 2 then r 4 (r 3 (r 4 x))
  else r 1 x

private theorem sectorLevi_chart (hand : Bool) (i : Fin 4) (x : MatterSector hand) :
    matterProduct hand (sectorLevi hand i x) =
      (leviAction hand i (matterProduct hand x).1, (matterProduct hand x).2) := by
  have h (j : Fin 5) (z : MatterSector hand) :
      matterProduct hand (sectorAction hand (d5Generator j) z) =
        (d5Action hand j (matterProduct hand z).1,(matterProduct hand z).2) := by
    have hj : (d5Generator j).val < 6 := by
      change j.val + 1 < 6
      omega
    rw [product_action, if_pos hj]
    rfl
  unfold sectorLevi leviAction
  simp only
  split
  · exact h 4 x
  · split
    · exact h 3 x
    · split
      · rw [h, h, h]
      · exact h 1 x

/-- The four insertions are words in the actual E8 root reflections. -/
def physicalLevi (hand : Bool) (i : Fin 4) (x : PhysicalSpin hand) : PhysicalSpin hand :=
  ⟨sectorLevi hand i x.1, by
    rw [sectorLevi_chart]
    exact (leviReflect hand i ⟨(matterProduct hand x.1).1,x.2⟩).2⟩

theorem physicalLevi_intertwines (hand : Bool) (i : Fin 4) (x : PhysicalSpin hand) :
    physicalSpinEquiv hand (physicalLevi hand i x) =
      (ParticleD5.reflect i (physicalSpinEquiv hand x).1, (physicalSpinEquiv hand x).2) := by
  let z : SpinBranch hand := ⟨(matterProduct hand x.1).1,x.2⟩
  have h : physicalBranchProduct hand 2 (physicalLevi hand i x) =
      (leviReflect hand i z, (matterProduct hand x.1).2) := by
    apply Prod.ext
    · apply Subtype.ext
      change (matterProduct hand (sectorLevi hand i x.1)).1 = leviAction hand i _
      rw [sectorLevi_chart]
    · change (matterProduct hand (sectorLevi hand i x.1)).2 = _
      rw [sectorLevi_chart]
  change ((spinEquiv hand).prodCongr (Equiv.refl _))
    (physicalBranchProduct hand 2 (physicalLevi hand i x)) = _
  rw [h]
  exact Prod.ext (levi_intertwines hand i z) rfl

private theorem physicalLevi_inv (hand : Bool) (i : Fin 4) :
    Function.Involutive (physicalLevi hand i) := by
  intro x
  apply (physicalSpinEquiv hand).injective
  rw [physicalLevi_intertwines, physicalLevi_intertwines]
  exact Prod.ext ((ParticleD5.walk (fun _ => 1) (fun _ => zero_lt_one)).involutive i _) rfl

/-- A genuine positive-rate colour/weak chain on the 48 roots of one
physical spin sector. It is stochastic even when a reflection holds a state. -/
def physicalLeviWalk (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (PhysicalSpin hand) (Fin 4) where
  reflection i := ⟨physicalLevi hand i, physicalLevi hand i,
    physicalLevi_inv hand i, physicalLevi_inv hand i⟩
  involutive := physicalLevi_inv hand
  rate := rate
  nonneg i := (pos i).le
  total_pos := (leviWalk hand rate pos).total_pos

/-- A generator together with a diagonal matter-only insertion on arrival.
Taking the weight identically one retains the calibrated labelled probability. -/
structure Insertion where
  generator : Fin 4
  weight : ParticleD5.Spinor → ℝ

variable {X : Type*} [Fintype X] [DecidableEq X]

def insertedMatrix (W : ParticleWalk.Walk X (Fin 4)) (matter : X → ParticleD5.Spinor)
    (u : Insertion) : Matrix X X ℝ :=
  fun x y => if y = W.reflection u.generator x then
    W.rate u.generator / (∑ i, W.rate i) * u.weight (matter y) else 0

def orderedTransfer (W : ParticleWalk.Walk X (Fin 4)) (matter : X → ParticleD5.Spinor) :
    List Insertion → Matrix X X ℝ
  | [] => 1
  | u :: us => insertedMatrix W matter u * orderedTransfer W matter us

theorem orderedTransfer_cons (W : ParticleWalk.Walk X (Fin 4))
    (matter : X → ParticleD5.Spinor) (u : Insertion) (us : List Insertion) (x y : X) :
    orderedTransfer W matter (u::us) x y =
      (W.rate u.generator / ∑ i, W.rate i) *
      u.weight (matter (W.reflection u.generator x)) *
      orderedTransfer W matter us (W.reflection u.generator x) y := by
  rw [orderedTransfer, Matrix.mul_apply]
  simp [insertedMatrix, ite_mul]

abbrev physicalMatter (hand : Bool) (x : PhysicalSpin hand) : ParticleD5.Spinor :=
  (physicalSpinEquiv hand x).1

abbrev physicalFamily (hand : Bool) (x : PhysicalSpin hand) : Fin 3 :=
  (physicalSpinEquiv hand x).2

/-- For arbitrary insertions, family is a spectator. Both the probability
calibration and the signed diagonal weights agree with the single-family
matter transfer, and cross-family entries vanish identically. -/
theorem physical_orderedTransfer (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (us : List Insertion) (x y : PhysicalSpin hand) :
    orderedTransfer (physicalLeviWalk hand rate pos) (physicalMatter hand) us x y =
      if physicalFamily hand x = physicalFamily hand y then
        orderedTransfer (ParticleD5.walk rate pos) id us (physicalMatter hand x) (physicalMatter hand y)
      else 0 := by
  induction us generalizing x with
  | nil =>
    simp only [orderedTransfer, Matrix.one_apply]
    have he : x = y ↔ physicalMatter hand x = physicalMatter hand y ∧
        physicalFamily hand x = physicalFamily hand y := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨hm,hf⟩
        exact (physicalSpinEquiv hand).injective (Prod.ext hm hf)
    by_cases hf : physicalFamily hand x = physicalFamily hand y <;> simp [hf, he]
  | cons u us ih =>
    rw [orderedTransfer_cons]
    have hm : physicalMatter hand ((physicalLeviWalk hand rate pos).reflection u.generator x) =
        (ParticleD5.walk rate pos).reflection u.generator (physicalMatter hand x) :=
      congrArg (fun p : ParticleD5.Spinor × Fin 3 => p.1) (physicalLevi_intertwines hand u.generator x)
    have hf : physicalFamily hand ((physicalLeviWalk hand rate pos).reflection u.generator x) =
        physicalFamily hand x := by
      have h := congrArg (fun p : ParticleD5.Spinor × Fin 3 => p.2)
        (physicalLevi_intertwines hand u.generator x)
      exact h
    rw [ih, hm, hf, orderedTransfer_cons]
    split_ifs <;> simp [physicalLeviWalk, ParticleD5.walk, ParticleD5.weightedWalk]

/-- A direct readout version in which the same spinor inputs are prepared
in arbitrary family copies of the actual roots. -/
theorem family_transfer_from_physical_roots (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (us : List Insertion) (x y : ParticleD5.Spinor) (a b : Fin 3) :
    orderedTransfer (physicalLeviWalk hand rate pos) (physicalMatter hand) us
      ((physicalSpinEquiv hand).symm (x,a)) ((physicalSpinEquiv hand).symm (y,b)) =
      if a = b then orderedTransfer (ParticleD5.walk rate pos) id us x y else 0 := by
  rw [physical_orderedTransfer]
  simp only [physicalMatter, physicalFamily, Equiv.apply_symm_apply]

omit [Fintype X] in
/-- The unweighted insertion has precisely its event probability in the
actual generator-labelled walk, and summing the events recovers the kernel. -/
theorem sum_unit_insertions (W : ParticleWalk.Walk X (Fin 4))
    (matter : X → ParticleD5.Spinor) (x y : X) :
    (∑ i : Fin 4, insertedMatrix W matter ⟨i,fun _ => 1⟩ x y) = W.kernel x y := by
  unfold ParticleWalk.Walk.kernel
  have he (i : Fin 4) : insertedMatrix W matter ⟨i,fun _ => 1⟩ x y =
      (if W.reflection i x = y then W.rate i else 0) / (∑ j, W.rate j) := by
    by_cases hi : W.reflection i x = y
    · rw [insertedMatrix, if_pos hi.symm, if_pos hi, mul_one]
    · rw [insertedMatrix, if_neg (Ne.symm hi), if_neg hi, zero_div]
  simp_rw [he, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

private theorem physical_reflection_match (hand : Bool) (i : Fin 4)
    (x y : ParticleD5.Spinor) (a b : Fin 3) :
    physicalLevi hand i ((physicalSpinEquiv hand).symm (x,a)) =
      (physicalSpinEquiv hand).symm (y,b) ↔ ParticleD5.reflect i x = y ∧ a=b := by
  constructor
  · intro h
    have he := congrArg (physicalSpinEquiv hand) h
    rw [physicalLevi_intertwines] at he
    simpa only [Equiv.apply_symm_apply, Prod.mk.injEq] using he
  · rintro ⟨hm,hf⟩
    apply (physicalSpinEquiv hand).injective
    rw [physicalLevi_intertwines]
    simp [hm,hf]

/-- The observable unlabelled stochastic transition still preserves family
exactly and reproduces the single-family measured kernel. -/
theorem physical_kernel_block (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : ParticleD5.Spinor) (a b : Fin 3) :
    (physicalLeviWalk hand rate pos).kernel
      ((physicalSpinEquiv hand).symm (x,a)) ((physicalSpinEquiv hand).symm (y,b)) =
      if a = b then (ParticleD5.walk rate pos).kernel x y else 0 := by
  classical
  unfold ParticleWalk.Walk.kernel
  have he (i : Fin 4) :
      (physicalLeviWalk hand rate pos).reflection i ((physicalSpinEquiv hand).symm (x,a)) =
        (physicalSpinEquiv hand).symm (y,b) ↔
        (ParticleD5.walk rate pos).reflection i x = y ∧ a=b :=
    physical_reflection_match hand i x y a b
  simp_rw [he]
  by_cases hab : a=b <;> simp [hab, physicalLeviWalk, ParticleD5.walk, ParticleD5.weightedWalk]

private theorem isolate_generator (i : Fin 4) :
    ∃ x : ParticleD5.Spinor, ParticleD5.reflect i x ≠ x ∧
      ∀ j : Fin 4, j ≠ i → ParticleD5.reflect j x ≠ ParticleD5.reflect i x := by
  have h : ∀ i : Fin 4, ∃ x : ParticleD5.Spinor, ParticleD5.reflect i x ≠ x ∧
      ∀ j : Fin 4, j ≠ i → ParticleD5.reflect j x ≠ ParticleD5.reflect i x := by decide
  exact h i

/-- Each positive colour/weak rate can be calibrated as a single
off-diagonal measured transition in any physical family. -/
theorem generator_calibrated_by_actual_kernel (hand : Bool) (rate : Fin 4 → ℝ)
    (pos : ∀ i, 0 < rate i) (i : Fin 4) :
    ∃ x y : ParticleD5.Spinor, x ≠ y ∧
      ∀ a : Fin 3, (physicalLeviWalk hand rate pos).kernel
        ((physicalSpinEquiv hand).symm (x,a)) ((physicalSpinEquiv hand).symm (y,a)) =
        rate i / (∑ j, rate j) := by
  classical
  obtain ⟨x,hx,huniq⟩ := isolate_generator i
  refine ⟨x,ParticleD5.reflect i x,Ne.symm hx,?_⟩
  intro a
  rw [physical_kernel_block, if_pos rfl]
  unfold ParticleWalk.Walk.kernel
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [if_pos (show (ParticleD5.walk rate pos).reflection i x = ParticleD5.reflect i x from rfl)]
    rfl
  · intro j _ hj
    rw [if_neg (show (ParticleD5.walk rate pos).reflection j x ≠
      ParticleD5.reflect i x from huniq j hj)]
  · simp

private theorem label_preserved (i : Fin 4) (x : ParticleD5.Spinor) :
    ParticleD5.label (ParticleD5.reflect i x) = ParticleD5.label x := by
  have h : ∀ (i : Fin 4) (x : ParticleD5.Spinor),
      ParticleD5.label (ParticleD5.reflect i x) = ParticleD5.label x := by decide
  exact h i x

/-- In the single-family chart every generator preserves the matter class,
so a dressed line between distinct matter classes has zero transfer. -/
theorem orderedTransfer_zero_of_matter_ne (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (us : List Insertion) (x y : ParticleD5.Spinor)
    (h : ParticleD5.label x ≠ ParticleD5.label y) :
    orderedTransfer (ParticleD5.walk rate pos) id us x y = 0 := by
  induction us generalizing x with
  | nil =>
    simp [orderedTransfer, show x ≠ y from fun he => h (he ▸ rfl)]
  | cons u us ih =>
    have h' : ParticleD5.label ((ParticleD5.walk rate pos).reflection u.generator x) ≠
        ParticleD5.label y := by
      change ParticleD5.label (ParticleD5.reflect u.generator x) ≠ ParticleD5.label y
      rwa [label_preserved]
    rw [orderedTransfer_cons, ih _ h', mul_zero]

theorem physical_zero_of_matter_ne (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (us : List Insertion) (x y : PhysicalSpin hand)
    (h : ParticleD5.label (physicalMatter hand x) ≠ ParticleD5.label (physicalMatter hand y)) :
    orderedTransfer (physicalLeviWalk hand rate pos) (physicalMatter hand) us x y = 0 := by
  rw [physical_orderedTransfer]
  split
  · exact orderedTransfer_zero_of_matter_ne rate pos us _ _ h
  · rfl

/-- Ordinary multi-step probabilities of the actual positive E8 chain also
agree exactly in each family, after summing over all generator labels. -/
theorem physical_stepProb_block (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (n : ℕ) (x y : ParticleD5.Spinor) (a b : Fin 3) :
    (physicalLeviWalk hand rate pos).stepProb n
      ((physicalSpinEquiv hand).symm (x,a)) ((physicalSpinEquiv hand).symm (y,b)) =
      if a=b then (ParticleD5.walk rate pos).stepProb n x y else 0 := by
  classical
  induction n generalizing x y a b with
  | zero =>
    simp only [ParticleWalk.Walk.stepProb, Equiv.symm_apply_eq, Equiv.apply_symm_apply, Prod.mk.injEq]
    by_cases hab : a=b <;> simp [hab]
  | succ n ih =>
    rw [ParticleWalk.Walk.stepProb, ← (physicalSpinEquiv hand).symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [ih, physical_kernel_block, ParticleWalk.Walk.stepProb]
    by_cases hab : a=b
    · subst b
      rw [if_pos rfl]
      apply Finset.sum_congr rfl
      intro z _
      have he (c : Fin 3) :
          (if a=c then (ParticleD5.walk rate pos).stepProb n x z else 0) *
          (if c=a then (ParticleD5.walk rate pos).kernel z y else 0) =
          if c=a then (ParticleD5.walk rate pos).stepProb n x z *
            (ParticleD5.walk rate pos).kernel z y else 0 := by
        by_cases hc : c=a
        · simp [hc]
        · simp [hc, Ne.symm hc]
      simp_rw [he]
      simp
    · rw [if_neg hab]
      apply Finset.sum_eq_zero
      intro z _
      apply Finset.sum_eq_zero
      intro c _
      by_cases hac : a=c
      · have hcb : c ≠ b := fun he => hab (hac.trans he)
        simp [hac,hcb]
      · simp [hac]

end
end MarkovScattering.InteractionSymmetry.E8
