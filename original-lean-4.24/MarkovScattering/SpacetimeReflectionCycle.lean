import MarkovScattering.SpacetimeReflection

/-!
# Cell coordinates on the original even ring

The two-sublattice representation is related to the original Z/(2m) Markov
kernel by a bijection of observables. This identifies the reflected
operator as a parity-dependent choice of the parent cycle and its reverse.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators

private def reflectionDoubling (m : ℕ) : { f : ℤ →+ ZMod (2 * m) // f m = 0 } :=
  ⟨(AddMonoidHom.mulLeft (2 : ZMod (2 * m))).comp (Int.castAddHom (ZMod (2 * m))), by
    change (2 : ZMod (2 * m)) * ((m : ℤ) : ZMod (2 * m)) = 0
    rw [Int.cast_natCast, ← Nat.cast_ofNat (R := ZMod (2 * m)), ← Nat.cast_mul, ZMod.natCast_self]⟩

/-- Even sites in the original ring are reached by doubling the cell index. -/
def reflectionEvenSite (m : ℕ) : ZMod m →+ ZMod (2 * m) :=
  ZMod.lift m (reflectionDoubling m)

private theorem reflectionEvenSite_one (m : ℕ) : reflectionEvenSite m 1 = 2 := by
  simpa [reflectionEvenSite, reflectionDoubling] using ZMod.lift_coe m (reflectionDoubling m) 1

private theorem reflectionEvenSite_natCast (m j : ℕ) :
    reflectionEvenSite m (j : ZMod m) = ((2 * j : ℕ) : ZMod (2 * m)) := by
  rw [show (j : ZMod m) = j • (1 : ZMod m) by simp, map_nsmul, reflectionEvenSite_one]
  simp [nsmul_eq_mul, Nat.cast_mul, mul_comm]

/-- The site readout in the two-sublattice coordinates. -/
def reflectionPullCells (m : ℕ) (f : ZMod (2 * m) → ℂ) : CellObservable m :=
  fun j => (f (reflectionEvenSite m j), f (reflectionEvenSite m j + 1))

/-- Read a two-sublattice function as an observable on the original ring. -/
def reflectionReadCells (m : ℕ) (f : CellObservable m) (x : ZMod (2 * m)) : ℂ :=
  let j := ((x.val / 2 : ℕ) : ZMod m)
  if x.val % 2 = 0 then (f j).1 else (f j).2

private theorem reflectionEvenSite_vals (m : ℕ) [NeZero m] (j : ZMod m) :
    (reflectionEvenSite m j).val = 2 * j.val ∧
      (reflectionEvenSite m j + 1).val = 2 * j.val + 1 := by
  have heven : reflectionEvenSite m j = ((2 * j.val : ℕ) : ZMod (2 * m)) := by
    rw [← reflectionEvenSite_natCast, ZMod.natCast_zmod_val]
  have hodd : reflectionEvenSite m j + 1 = ((2 * j.val + 1 : ℕ) : ZMod (2 * m)) := by
    rw [heven, Nat.cast_add, Nat.cast_one]
  have h := ZMod.val_lt j
  constructor
  · rw [heven, ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega
  · rw [hodd, ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega

theorem reflectionPullCells_readCells (m : ℕ) [NeZero m] (f : CellObservable m) :
    reflectionPullCells m (reflectionReadCells m f) = f := by
  funext j
  obtain ⟨hevenVal, hoddVal⟩ := reflectionEvenSite_vals m j
  have hd0 : (2 * j.val) / 2 = j.val := by omega
  have hd1 : (2 * j.val + 1) / 2 = j.val := by omega
  have hmod0 : (2 * j.val) % 2 = 0 := by omega
  have hmod1 : (2 * j.val + 1) % 2 = 1 := by omega
  simp [reflectionPullCells, reflectionReadCells, hevenVal, hoddVal, hd0, hd1, hmod0, hmod1]

theorem reflectionReadCells_pullCells (m : ℕ) [NeZero (2 * m)] (f : ZMod (2 * m) → ℂ) :
    reflectionReadCells m (reflectionPullCells m f) = f := by
  funext x
  have hnat : x.val % 2 + 2 * (x.val / 2) = x.val := Nat.mod_add_div _ _
  dsimp only [reflectionReadCells, reflectionPullCells]
  rw [reflectionEvenSite_natCast]
  split
  · rename_i heven
    have h := show 2 * (x.val / 2) = x.val by omega
    rw [h, ZMod.natCast_zmod_val]
  · rename_i hodd
    rw [← Nat.cast_one, ← Nat.cast_add, show 2 * (x.val / 2) + 1 = x.val by omega,
      ZMod.natCast_zmod_val]

/-- Apply the biased cycle kernel to a complex observable. -/
def complexCycleOperator (n : ℕ) [NeZero n] (η : ℝ) (f : ZMod n → ℂ) : ZMod n → ℂ :=
  fun x => ∑ y : ZMod n, (cycleKernel n η x y : ℂ) * f y

theorem complexCycleOperator_apply (n : ℕ) [NeZero n] (η : ℝ)
    (f : ZMod n → ℂ) (x : ZMod n) :
    complexCycleOperator n η f x =
      cycleForward η * f (x + 1) + cycleBackward η * f (x - 1) := by
  classical
  unfold complexCycleOperator
  simp_rw [cycleKernel, cycleWeight, add_div, ite_div, zero_div, Complex.ofReal_add,
    apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp [cycleForward, cycleBackward]

private theorem reflectionEvenSite_add_one (m : ℕ) (j : ZMod m) :
    reflectionEvenSite m (j + 1) = reflectionEvenSite m j + 2 := by
  rw [map_add, reflectionEvenSite_one]

private theorem reflectionEvenSite_sub_one (m : ℕ) (j : ZMod m) :
    reflectionEvenSite m (j - 1) = reflectionEvenSite m j - 2 := by
  rw [map_sub, reflectionEvenSite_one]

/-- The ordinary biased ring operator is exactly the ordinary cell operator
when written in the two-sublattice coordinates. -/
theorem complexCycleOperator_pullCells (m : ℕ) [NeZero (2 * m)] (η : ℝ)
    (f : ZMod (2 * m) → ℂ) :
    reflectionPullCells m (complexCycleOperator (2 * m) η f) =
      cellCycleOperator m η (reflectionPullCells m f) := by
  funext j
  have hback : reflectionEvenSite m (j - 1) + 1 = reflectionEvenSite m j - 1 := by
    rw [reflectionEvenSite_sub_one]
    ring
  have hforward : reflectionEvenSite m (j + 1) = reflectionEvenSite m j + 1 + 1 := by
    rw [reflectionEvenSite_add_one]
    ring
  simp only [reflectionPullCells, cellCycleOperator, complexCycleOperator_apply, hback, hforward,
    add_sub_cancel_right]

/-- Reflection is the same walk on the original ring, with the bias reversed
on odd sites. Its two-sublattice representation is computed via the bijection. -/
def reflectedRingOperator (m : ℕ) (η : ℝ) (f : ZMod (2 * m) → ℂ) :
    ZMod (2 * m) → ℂ :=
  reflectionReadCells m (cycleReflection m η (reflectionPullCells m f))

/-- On each even site the reflected walk uses the original row. On each odd
site it uses the row with reversed bias. -/
theorem reflectedRingOperator_at_site (m : ℕ) [NeZero m] [NeZero (2 * m)] (η : ℝ)
    (f : ZMod (2 * m) → ℂ) (x : ZMod (2 * m)) :
    reflectedRingOperator m η f x =
      if x.val % 2 = 0 then complexCycleOperator (2 * m) η f x
      else complexCycleOperator (2 * m) (-η) f x := by
  let g (x : ZMod (2 * m)) : ℂ :=
    if x.val % 2 = 0 then complexCycleOperator (2 * m) η f x
    else complexCycleOperator (2 * m) (-η) f x
  have hpull : reflectionPullCells m g = cycleReflection m η (reflectionPullCells m f) := by
    funext j
    obtain ⟨he, ho⟩ := reflectionEvenSite_vals m j
    have hev : (reflectionEvenSite m j).val % 2 = 0 := by omega
    have hod : (reflectionEvenSite m j + 1).val % 2 ≠ 0 := by omega
    have henergy : cycleEnergy (-η) = cycleEnergy η := by simp [cycleEnergy, add_comm]
    have h1 : cycleForward (-η) = cycleBackward η := by
      simp [cycleForward, cycleBackward, henergy]
    have h2 : cycleBackward (-η) = cycleForward η := by
      simp [cycleForward, cycleBackward, henergy]
    have hback : reflectionEvenSite m (j - 1) + 1 = reflectionEvenSite m j - 1 := by
      rw [reflectionEvenSite_sub_one]
      ring
    have hforward : reflectionEvenSite m (j + 1) = reflectionEvenSite m j + 1 + 1 := by
      rw [reflectionEvenSite_add_one]
      ring
    simp only [g, reflectionPullCells, cycleReflection, complexCycleOperator_apply,
      if_pos hev, if_neg hod, hback, hforward, add_sub_cancel_right, h1, h2]
    exact Prod.ext rfl (add_comm _ _)
  change reflectedRingOperator m η f x = g x
  unfold reflectedRingOperator
  rw [← hpull, reflectionReadCells_pullCells]

/-- The Markov kernel defining the reflected walk on the original ring. -/
def reflectedRingKernel (m : ℕ) (η : ℝ) (x y : ZMod (2 * m)) : ℝ :=
  if x.val % 2 = 0 then cycleKernel (2 * m) η x y else cycleKernel (2 * m) (-η) x y

theorem reflectedRingKernel_stochastic (m : ℕ) [NeZero (2 * m)] (η : ℝ) :
    (∀ x y, 0 ≤ reflectedRingKernel m η x y) ∧
      ∀ x, ∑ y : ZMod (2 * m), reflectedRingKernel m η x y = 1 := by
  constructor
  · intro x y
    unfold reflectedRingKernel
    split <;> exact (cycleKernel_doublyStochastic _ _).1 x y
  · intro x
    by_cases h : x.val % 2 = 0
    · simpa only [reflectedRingKernel, if_pos h] using
        (cycleKernel_doublyStochastic _ η).2.1 x
    · simpa only [reflectedRingKernel, if_neg h] using
        (cycleKernel_doublyStochastic _ (-η)).2.1 x

theorem reflectedRingOperator_eq_kernel (m : ℕ) [NeZero m] [NeZero (2 * m)] (η : ℝ)
    (f : ZMod (2 * m) → ℂ) (x : ZMod (2 * m)) :
    reflectedRingOperator m η f x = ∑ y : ZMod (2 * m), (reflectedRingKernel m η x y : ℂ) * f y := by
  rw [reflectedRingOperator_at_site]
  by_cases h : x.val % 2 = 0 <;> simp [reflectedRingKernel, complexCycleOperator, h]

/-- On the original even ring, the reflected operator squares to
the biased Markov operator composed with its reverse. -/
theorem reflectedRingOperator_square (m : ℕ) [NeZero m] [NeZero (2 * m)] (η : ℝ)
    (f : ZMod (2 * m) → ℂ) :
    reflectedRingOperator m η (reflectedRingOperator m η f) =
      complexCycleOperator (2 * m) η (complexCycleOperator (2 * m) (-η) f) := by
  unfold reflectedRingOperator
  rw [reflectionPullCells_readCells, cycleReflection_square,
    ← complexCycleOperator_pullCells, ← complexCycleOperator_pullCells,
    reflectionReadCells_pullCells]

end

end MarkovScattering.Spacetime
