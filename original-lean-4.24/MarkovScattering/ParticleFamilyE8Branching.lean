import MarkovScattering.ParticleFamilyE8D5
import MarkovScattering.ParticleFamilyProductWalk

/-! Switching on A2 joins each of the three fixed-family D5 branches across
the three family coordinates. The factorization is at the kernel level. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

/-- The three A2 root reflections are two simple reflections and their
conjugate, acting as all three transpositions of the family labels. -/
def a2Action (hand : Bool) (i : Fin 3) (x : Fin 3) : Fin 3 :=
  let a := familyAction hand 6
  let b := familyAction hand 7
  if i = 0 then a x
  else if i = 1 then b x
  else a (b (a x))

private theorem a2_involutive (hand : Bool) (i : Fin 3) :
    Function.Involutive (a2Action hand i) := by
  have h (b : Bool) : ∀ (j : Fin 3) (v : Fin 3),
      a2Action b j (a2Action b j v) = v := by cases b <;> decide
  exact h hand i

theorem a2_unique_move (hand : Bool) (x y : Fin 3) (h : x ≠ y) :
    ∃! i : Fin 3, a2Action hand i x = y := by
  have hc : ∀ (b : Bool) (u v : Fin 3), u ≠ v →
      ∃ i : Fin 3, a2Action b i u = v ∧
        ∀ j : Fin 3, a2Action b j u = v → j = i := by decide
  exact hc hand x y h

def a2Walk (hand : Bool) (rate : Fin 3 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (Fin 3) (Fin 3) where
  reflection i := ⟨a2Action hand i, a2Action hand i, a2_involutive hand i, a2_involutive hand i⟩
  involutive := a2_involutive hand
  rate := rate
  nonneg i := (pos i).le
  total_pos := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

theorem family_communicates (hand : Bool) (rate : Fin 3 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : Fin 3) : (a2Walk hand rate pos).Communicates x y := by
  let W := a2Walk hand rate pos
  apply (W.communicates_iff_reaches _ _).2
  by_cases h : x = y
  · rw [h]
    exact W.reaches_self y
  · obtain ⟨i, hi, _⟩ := a2_unique_move hand x y h
    exact W.reaches_append (W.reaches_self x) ((W.kernel_pos_iff _ _).2 ⟨i, pos i, hi⟩)

def d5A2Walk (hand : Bool) (rateD : Fin 5 → ℝ) (posD : ∀ i, 0 < rateD i)
    (rateA : Fin 3 → ℝ) (posA : ∀ i, 0 < rateA i) :=
  productWalk (d5Walk hand rateD posD) (a2Walk hand rateA posA)

/-- The A2 moves act only on the family label even before passing to
communication classes. This definition applies the actual E8 reflections. -/
def a2SectorAction (hand : Bool) (i : Fin 3) (x : MatterSector hand) : MatterSector hand :=
  let a := sectorAction hand 6
  let b := sectorAction hand 7
  if i = 0 then a x else if i = 1 then b x else a (b (a x))

private theorem e6_projection (hand : Bool) (x : MatterSector hand) (i : Fin 5) :
    matterProduct hand (sectorAction hand (d5Generator i) x) =
      (d5Action hand i (matterProduct hand x).1, (matterProduct hand x).2) := by
  have h : (d5Generator i).val < 6 := by
    change i.val + 1 < 6
    omega
  rw [product_action, if_pos h]
  rfl

private theorem a2_projection (hand : Bool) (x : MatterSector hand) (i : Fin 3) :
    matterProduct hand (a2SectorAction hand i x) =
      ((matterProduct hand x).1, a2Action hand i (matterProduct hand x).2) := by
  have ha (y : MatterSector hand) :
      matterProduct hand (sectorAction hand 6 y) =
        ((matterProduct hand y).1, familyAction hand 6 (matterProduct hand y).2) := by
    rw [product_action, if_neg (by decide)]
  have hb (y : MatterSector hand) :
      matterProduct hand (sectorAction hand 7 y) =
        ((matterProduct hand y).1, familyAction hand 7 (matterProduct hand y).2) := by
    rw [product_action, if_neg (by decide)]
  unfold a2SectorAction a2Action
  split
  · exact ha x
  · split
    · exact hb x
    · rw [ha, hb, ha]

/-- The product kernel uses genuine D5 × A2 reflections of the E8 roots. -/
theorem d5A2_intertwines (hand : Bool) (rateD : Fin 5 → ℝ) (posD : ∀ i, 0 < rateD i)
    (rateA : Fin 3 → ℝ) (posA : ∀ i, 0 < rateA i) (i : Fin 5 ⊕ Fin 3) (x : MatterSector hand) :
    (d5A2Walk hand rateD posD rateA posA).reflection i (matterProduct hand x) =
      matterProduct hand (match i with
        | .inl j => sectorAction hand (d5Generator j) x
        | .inr j => a2SectorAction hand j x) := by
  cases i with
  | inl i => exact (e6_projection hand x i).symm
  | inr i => exact (a2_projection hand x i).symm

/-- Within one 81, positive D5 and A2 rates leave exactly the three D5
branch labels as communication invariants. -/
theorem d5A2_communicates_iff (hand : Bool) (rateD : Fin 5 → ℝ) (posD : ∀ i, 0 < rateD i)
    (rateA : Fin 3 → ℝ) (posA : ∀ i, 0 < rateA i) (x y : Fin 27 × Fin 3) :
    (d5A2Walk hand rateD posD rateA posA).Communicates x y ↔
      branch hand x.1 = branch hand y.1 := by
  rw [d5A2Walk, product_communicates_iff, d5_communicates_iff]
  exact ⟨And.left, fun h => ⟨h, family_communicates hand rateA posA _ _⟩⟩

abbrev PhysicalBranch (hand : Bool) (c : Fin 3) :=
  {x : MatterSector hand // branch hand (matterProduct hand x).1 = c}

def physicalBranchProduct (hand : Bool) (c : Fin 3) :
    PhysicalBranch hand c ≃ {u : Fin 27 // branch hand u = c} × Fin 3 where
  toFun x := (⟨(matterProduct hand x.1).1, x.2⟩, (matterProduct hand x.1).2)
  invFun p := ⟨(matterProduct hand).symm (p.1.1,p.2), by simp [p.1.2]⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp

/-- The 48-state physical spin branch is one old spinor for each family. -/
def physicalSpinEquiv (hand : Bool) : PhysicalBranch hand 2 ≃ ParticleD5.Spinor × Fin 3 :=
  (physicalBranchProduct hand 2).trans ((spinEquiv hand).prodCongr (Equiv.refl _))

theorem d5A2_branch_sizes : ∀ (hand : Bool) (c : Fin 3),
    Fintype.card ({u : Fin 27 // branch hand u = c} × Fin 3) =
      (![3,30,48] : Fin 3 → ℕ) c := by decide

end MarkovScattering.ParticleFamily.E8
