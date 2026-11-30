import MarkovScattering.ParticleD5
import MarkovScattering.ParticleNeutralCartan

/-!
The normalized neutral trace model and the (D_5) restricted reflection
walk have the same weight occurrences and Cartan axes in this one-family
example. The colour orientation below makes the quark doublet a triplet.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5

open ParticleNeutralInventory

/-- Integral weak, colour, oriented-colour and central coordinates. -/
structure IntegralAxes where
  w : ℤ
  c : ℤ
  t : ℤ
  q : ℤ
  deriving DecidableEq

def IntegralAxes.toReal (a : IntegralAxes) : Axes := ⟨a.w, a.c, a.t, a.q⟩

def cartanAxes (x : Spinor) : IntegralAxes :=
  let s := fun i => (minus (x.1 i) : ℤ)
  ⟨s 4 - s 3, s 0 - s 1, s 0 + s 1 - 2 * s 2, sixHypercharge x⟩

theorem cartanAxes_formulas : ∀ x : Spinor,
    let w := twiceWeight x.1
    2 * (cartanAxes x).w = w 3 - w 4 ∧
      2 * (cartanAxes x).c = w 1 - w 0 ∧
      2 * (cartanAxes x).t = 2 * w 2 - w 0 - w 1 := by
  decide

def oneFamily : Inventory (Fin 1) (Fin 1) Bool Bool :=
  ⟨fun _ => 1, fun _ => true, fun _ => -3,
    fun weakBits => if weakBits then 2 else -4, fun _ => false,
    fun weakBits => if weakBits then 6 else 0⟩

abbrev FamilyWeights := Weight (Fin 1) (Fin 1) Bool Bool

private def colourPort (c : Fin 3) : Fin 5 := ⟨c.val, c.isLt.trans (by decide)⟩

private def weakMinus (w : Fin 2) : Fin 5 := if w = 0 then 4 else 3

/-- List the spinor coordinates in the tensor-product basis of the six
Levi modules. -/
def familySigns : FamilyWeights → Signs
  | .inl (_, w, c) => fun i => i == colourPort c || i == weakMinus w
  | .inr (.inl (_, w)) => fun i => i.val < 3 || i == weakMinus w
  | .inr (.inr (.inl (b, c))) => fun i => if i.val < 3 then i != colourPort c else b
  | .inr (.inr (.inr b)) => fun i => i.val ≥ 3 && b

private theorem familySigns_even : ∀ i, EvenSigns (familySigns i) := by
  decide

def familyWeight (i : FamilyWeights) : Spinor := ⟨familySigns i, familySigns_even i⟩

private theorem familyWeight_bijective : Function.Bijective familyWeight := by
  constructor
  · change ∀ (a b : FamilyWeights), familyWeight a = familyWeight b → a = b
    letI : DecidableEq FamilyWeights := inferInstance
    decide
  · unfold Function.Surjective
    decide

noncomputable def familyEquiv : FamilyWeights ≃ Spinor :=
  Equiv.ofBijective familyWeight familyWeight_bijective

private def weakInt (u : Fin 2) : ℤ := if u = 0 then 1 else -1

private def colourInt (i : Fin 3) : ℤ := if i = 0 then 1 else if i = 1 then -1 else 0

private def orientedInt (i : Fin 3) : ℤ := if i = 2 then -2 else 1

private def modelAxes : FamilyWeights → IntegralAxes
  | .inl (_, w, c) => ⟨weakInt w, colourInt c, orientedInt c, 1⟩
  | .inr (.inl (_, w)) => ⟨weakInt w, 0, 0, -3⟩
  | .inr (.inr (.inl (b, c))) => ⟨0, -colourInt c, -orientedInt c, if b then 2 else -4⟩
  | .inr (.inr (.inr b)) => ⟨0, 0, 0, if b then 6 else 0⟩

private theorem cartanAxes_eq_model : ∀ i, cartanAxes (familyWeight i) = modelAxes i := by
  decide

private theorem modelAxes_toReal (i : FamilyWeights) :
    (modelAxes i).toReal = oneFamily.axes i := by
  rcases i with ⟨_, w, c⟩ | ⟨_, w⟩ | ⟨b, c⟩ | b
  · simp [modelAxes, IntegralAxes.toReal, Inventory.axes, oneFamily, orientation,
      weakInt, colourInt, orientedInt, weakWeight, colourWeight, orientedWeight,
      apply_ite (Int.cast : ℤ → ℝ)]
  · simp [modelAxes, IntegralAxes.toReal, Inventory.axes, oneFamily, weakInt, weakWeight,
      apply_ite (Int.cast : ℤ → ℝ)]
  · simp [modelAxes, IntegralAxes.toReal, Inventory.axes, oneFamily, orientation,
      colourInt, orientedInt, colourWeight, orientedWeight, apply_ite (Int.cast : ℤ → ℝ)]
    split_ifs <;> norm_num
  · simp [modelAxes, IntegralAxes.toReal, Inventory.axes, oneFamily, apply_ite (Int.cast : ℤ → ℝ)]

theorem familyEquiv_preserves_Cartan_axes (i : FamilyWeights) :
    (cartanAxes (familyEquiv i)).toReal = oneFamily.axes i := by
  change (cartanAxes (familyWeight i)).toReal = oneFamily.axes i
  rw [cartanAxes_eq_model, modelAxes_toReal]

def familyLabel : FamilyWeights → Matter
  | .inl _ => .quarkDoublet
  | .inr (.inl _) => .leptonDoublet
  | .inr (.inr (.inl (false, _))) => .antiUp
  | .inr (.inr (.inl (true, _))) => .antiDown
  | .inr (.inr (.inr false)) => .neutrinoPartner
  | .inr (.inr (.inr true)) => .positronType

theorem familyEquiv_preserves_labels (i : FamilyWeights) :
    label (familyEquiv i) = familyLabel i :=
  (show ∀ j, label (familyWeight j) = familyLabel j by decide) i

/-- The abstract weak and colour weight occurrences are the communicating
classes of the positive-rate walk, with the table labels. -/
theorem family_communicates_iff (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (i j : FamilyWeights) :
    (walk rate pos).Communicates (familyEquiv i) (familyEquiv j) ↔ familyLabel i = familyLabel j := by
  rw [communicates_iff_label, familyEquiv_preserves_labels, familyEquiv_preserves_labels]

/-- The integral Cartan moments can be evaluated directly on the spinor states. -/
def integralTrace (a b c d : ℕ) : ℤ :=
  ∑ x : Spinor,
    let p := cartanAxes x
    p.w ^ a * p.c ^ b * p.t ^ c * p.q ^ d

theorem trace_eq_integralTrace (a b c d : ℕ) :
    oneFamily.trace a b c d = (integralTrace a b c d : ℝ) := by
  unfold Inventory.trace integralTrace
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow]
  rw [← Equiv.sum_comp familyEquiv]
  apply Finset.sum_congr rfl
  intro i _
  rw [← familyEquiv_preserves_Cartan_axes]
  rfl

/-- All 18 normalized traces for the source's one-family spinor, including
the two pure sixth readings used to exclude larger coroot weights. -/
theorem spinor_neutral_measurements :
    CartanReadings oneFamily 1 ∧ oneFamily.trace 6 0 0 0 = 8 ∧ oneFamily.trace 0 6 0 0 = 8 := by
  have h (a b c d : ℕ) (z : ℤ) (hz : integralTrace a b c d = z) :
      oneFamily.trace a b c d = (z : ℝ) := by rw [trace_eq_integralTrace, hz]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa using h 4 0 0 0 8 (by decide)
  · simpa using h 0 4 0 0 8 (by decide)
  · simpa using h 2 2 0 0 4 (by decide)
  · simpa using h 2 0 0 2 24 (by decide)
  · simpa using h 0 2 0 2 44 (by decide)
  · simpa using h 0 0 0 4 2280 (by decide)
  · simpa using h 2 2 0 1 4 (by decide)
  · simpa using h 2 0 3 0 (-12) (by decide)
  · simpa using h 4 0 0 1 0 (by decide)
  · simpa using h 0 4 0 1 0 (by decide)
  · simpa using h 0 2 0 3 (-108) (by decide)
  · simpa using h 0 0 5 0 0 (by decide)
  · simpa using h 0 0 0 5 4320 (by decide)
  · simpa using h 2 2 0 2 4 (by decide)
  · simpa using h 0 2 0 4 548 (by decide)
  · simpa using h 0 0 0 6 60600 (by decide)
  · simpa using h 6 0 0 0 8 (by decide)
  · simpa using h 0 6 0 0 8 (by decide)

theorem spinor_recovered_inventory : Recovered oneFamily 1 :=
  recover_from_cartan_traces oneFamily 1 spinor_neutral_measurements.1

end MarkovScattering.ParticleD5
