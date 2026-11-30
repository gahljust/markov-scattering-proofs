import MarkovScattering.ParticleFamilyE8D5
import MarkovScattering.ParticleFamilySupport

/-! The 16-sector of every E8 family carries the same colour/weak reflection
kernel as the established D5 table, with charge conjugation on the opposite sector. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

/-- The Euclidean port swaps (0 1), (1 2), (0 2), (3 4), expressed as
words in the five Bourbaki D5 generators. -/
def leviAction (hand : Bool) (i : Fin 4) (x : Fin 27) : Fin 27 :=
  let r := d5Action hand
  if i = 0 then r 4 x
  else if i = 1 then r 3 x
  else if i = 2 then r 4 (r 3 (r 4 x))
  else r 1 x

private theorem levi_preserves (b : Bool) (i : Fin 4) (x : Fin 27) :
    branch b (leviAction b i x) = branch b x := by
  have h (hand : Bool) : ∀ (j : Fin 4) (u : Fin 27),
      branch hand (leviAction hand j u) = branch hand u := by
    cases hand <;> decide
  exact h b i x

def leviReflect (hand : Bool) (i : Fin 4) (x : SpinBranch hand) : SpinBranch hand :=
  ⟨leviAction hand i x, (levi_preserves hand i x).trans x.2⟩

/-- Actual restriction of the E8 reflections and the D5 even-spinor model
are intertwined by the Cartesian chart for each colour and weak reflection. -/
theorem levi_intertwines (hand : Bool) (i : Fin 4) (x : SpinBranch hand) :
    spinEquiv hand (leviReflect hand i x) = ParticleD5.reflect i (spinEquiv hand x) := by
  have h (b : Bool) : ∀ (j : Fin 4) (u : SpinBranch b),
      spinEquiv b (leviReflect b j u) = ParticleD5.reflect j (spinEquiv b u) := by
    cases b <;> decide
  exact h hand i x

private theorem levi_involutive (hand : Bool) (i : Fin 4) :
    Function.Involutive (leviReflect hand i) := by
  intro x
  apply (spinEquiv hand).injective
  rw [levi_intertwines, levi_intertwines]
  exact (ParticleD5.walk (fun _ => 1) (fun _ => zero_lt_one)).involutive i _

def leviWalk (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (SpinBranch hand) (Fin 4) where
  reflection i := ⟨leviReflect hand i, leviReflect hand i,
    levi_involutive hand i, levi_involutive hand i⟩
  involutive := levi_involutive hand
  rate := rate
  nonneg i := (pos i).le
  total_pos := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

/-- The conjugacy preserves actual probabilities, including holding rates,
for any assignment of positive colour and weak rates. -/
theorem levi_kernel (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : SpinBranch hand) :
    (leviWalk hand rate pos).kernel x y =
      (ParticleD5.walk rate pos).kernel (spinEquiv hand x) (spinEquiv hand y) := by
  classical
  unfold ParticleWalk.Walk.kernel
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : leviReflect hand i x = y ↔
      ParticleD5.reflect i (spinEquiv hand x) = spinEquiv hand y := by
    rw [← levi_intertwines]
    exact ⟨congrArg (spinEquiv hand), fun h => (spinEquiv hand).injective h⟩
  have he : (leviWalk hand rate pos).reflection i x = y ↔
      (ParticleD5.walk rate pos).reflection i (spinEquiv hand x) = spinEquiv hand y := hi
  by_cases h : (leviWalk hand rate pos).reflection i x = y
  · rw [if_pos h, if_pos (he.mp h)]
    rfl
  · rw [if_neg h, if_neg (fun hh => h (he.mpr hh))]

def matterLabel (hand : Bool) (x : SpinBranch hand) : ParticleD5.Matter :=
  ParticleD5.label (spinEquiv hand x)

theorem levi_communicates_iff (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : SpinBranch hand) :
    (leviWalk hand rate pos).Communicates x y ↔ matterLabel hand x = matterLabel hand y := by
  let W := leviWalk hand rate pos
  let V := ParticleD5.walk rate pos
  have hword (word : List (Fin 4)) (z : SpinBranch hand) :
      spinEquiv hand (word.foldl (fun u i => W.reflection i u) z) =
        word.foldl (fun u i => V.reflection i u) (spinEquiv hand z) := by
    induction word generalizing z with
    | nil => rfl
    | cons i word ih =>
      simp only [List.foldl_cons]
      rw [ih (W.reflection i z)]
      change _ = word.foldl _ (ParticleD5.reflect i (spinEquiv hand z))
      rw [show spinEquiv hand (W.reflection i z) = _ from levi_intertwines hand i z]
  have he : W.Reaches x y ↔ V.Reaches (spinEquiv hand x) (spinEquiv hand y) := by
    rw [reaches_iff_word, reaches_iff_word]
    constructor
    · rintro ⟨word, hw, h⟩
      exact ⟨word, hw, (hword word x).symm.trans (congrArg (spinEquiv hand) h)⟩
    · rintro ⟨word, hw, h⟩
      exact ⟨word, hw, (spinEquiv hand).injective ((hword word x).trans h)⟩
  rw [W.communicates_iff_reaches, he, ← V.communicates_iff_reaches]
  exact ParticleD5.communicates_iff_label rate pos _ _

theorem levi_class_size (hand : Bool) (label : ParticleD5.Matter) :
    (Finset.univ.filter fun x : SpinBranch hand => matterLabel hand x = label).card =
      ParticleD5.classSize label := by
  classical
  rw [← ParticleD5.class_sizes]
  apply Finset.card_bij (fun x _ => spinEquiv hand x)
  · intro x hx
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
  · intro x _ y _
    exact fun h => (spinEquiv hand).injective h
  · intro y hy
    refine ⟨(spinEquiv hand).symm y, ?_, (spinEquiv hand).apply_symm_apply y⟩
    simpa [matterLabel] using hy

/-- Physical integral charge coordinates are the old table multiplied by
the conjugation sign. This statement uses the original E8 Cartesian signs. -/
theorem levi_charge_table (hand : Bool) (x : SpinBranch hand) :
    let w := d5Cartesian hand x
    let c := w 0 + w 1 + w 2
    let u := w 3 + w 4
    (2*c - 3*u, c) =
      (2*spinGrad hand*(ParticleD5.classCharges (matterLabel hand x)).1,
        spinGrad hand*(ParticleD5.classCharges (matterLabel hand x)).2) := by
  have h (b : Bool) : ∀ x : SpinBranch b,
    let w := d5Cartesian b x
    let c := w 0 + w 1 + w 2
    let u := w 3 + w 4
    (2*c - 3*u, c) =
      (2*spinGrad b*(ParticleD5.classCharges (matterLabel b x)).1,
        spinGrad b*(ParticleD5.classCharges (matterLabel b x)).2) := by
    cases b <;> decide
  exact h hand x

end MarkovScattering.ParticleFamily.E8
