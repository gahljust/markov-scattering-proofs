import MarkovScattering.ParticleFamilyE8Branching
import MarkovScattering.ParticleFamilyE8Matter
import MarkovScattering.ParticleFamilyE8Geometry

/-! Read off the six established D5 multiplets in each of the three families
of one E8 spin branch. Family changes can be independently enabled. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

abbrev SpinWithFamily (hand : Bool) := SpinBranch hand × Fin 3

/-- Each of the 48 actual E8 roots has a D5 branch coordinate and a family
coordinate. This is the chart before charge conjugation to the old table. -/
def spinWithFamilyEquiv (hand : Bool) : PhysicalBranch hand 2 ≃ SpinWithFamily hand :=
  physicalBranchProduct hand 2

def spinWithFamilyLabel (hand : Bool) (x : SpinWithFamily hand) : ParticleD5.Matter × Fin 3 :=
  (matterLabel hand x.1, x.2)

/-- Family coordinate frozen: only the four colour/weak moves are active. -/
def familyLocked (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (SpinWithFamily hand) (Fin 4) where
  reflection i := ((leviWalk hand rate pos).reflection i).prodCongr (Equiv.refl _)
  involutive i x := Prod.ext ((leviWalk hand rate pos).involutive i x.1) rfl
  rate := rate
  nonneg i := (pos i).le
  total_pos := (leviWalk hand rate pos).total_pos

theorem locked_communicates_iff (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : SpinWithFamily hand) :
    (familyLocked hand rate pos).Communicates x y ↔
      spinWithFamilyLabel hand x = spinWithFamilyLabel hand y := by
  let W := familyLocked hand rate pos
  let V := leviWalk hand rate pos
  have hfold (word : List (Fin 4)) (z : SpinWithFamily hand) :
      word.foldl (fun u i => W.reflection i u) z =
        (word.foldl (fun u i => V.reflection i u) z.1, z.2) := by
    induction word generalizing z with
    | nil => rfl
    | cons i word ih => exact ih (W.reflection i z)
  rw [W.communicates_iff_reaches, reaches_iff_word]
  constructor
  · rintro ⟨word, hw, h⟩
    have h' := (hfold word x).symm.trans h
    have hx : V.Reaches x.1 y.1 := (reaches_iff_word V _ _).2
      ⟨word, hw, congrArg Prod.fst h'⟩
    have hs := congrArg (fun p : SpinWithFamily hand => p.2) h'
    change x.2 = y.2 at hs
    exact Prod.ext ((levi_communicates_iff hand rate pos _ _).1
      ((V.communicates_iff_reaches _ _).2 hx)) hs
  · intro h
    have hx : V.Communicates x.1 y.1 :=
      (levi_communicates_iff hand rate pos _ _).2 (congrArg Prod.fst h)
    obtain ⟨word, hw, he⟩ := (reaches_iff_word V _ _).1 hx.1
    exact ⟨word, hw, (hfold word x).trans (Prod.ext he (congrArg (fun p : ParticleD5.Matter × Fin 3 => p.2) h))⟩

/-- Family-active: the same matter label runs across one connected A2 orbit. -/
def leviFamily (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (ratesA : Fin 3 → ℝ) (posA : ∀ i, 0 < ratesA i) :=
  productWalk (leviWalk hand rate pos) (a2Walk hand ratesA posA)

theorem leviFamily_communicates_iff (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (ratesA : Fin 3 → ℝ) (posA : ∀ i, 0 < ratesA i) (x y : SpinWithFamily hand) :
    (leviFamily hand rate pos ratesA posA).Communicates x y ↔
      matterLabel hand x.1 = matterLabel hand y.1 := by
  rw [leviFamily, product_communicates_iff, levi_communicates_iff]
  exact ⟨And.left, fun h => ⟨h, family_communicates hand ratesA posA _ _⟩⟩

/-- The exact cell sizes of the family-locked model, six nonempty cells per
family. Each cell carries the single-family D5 charge pair. -/
theorem spinWithFamily_cell_sizes (hand : Bool) (m : ParticleD5.Matter) (f : Fin 3) :
    (Finset.univ.filter fun x : SpinWithFamily hand => spinWithFamilyLabel hand x = (m,f)).card =
      ParticleD5.classSize m := by
  classical
  rw [← levi_class_size hand m]
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact congrArg Prod.fst hx
  · intro x hx y hy h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact Prod.ext h ((congrArg Prod.snd hx).trans (congrArg Prod.snd hy).symm)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨(x,f), by simp [spinWithFamilyLabel, hx], rfl⟩

end MarkovScattering.ParticleFamily.E8
