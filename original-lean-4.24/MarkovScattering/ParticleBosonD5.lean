import MarkovScattering.ParticleD5
import Mathlib.Data.Fintype.Sum

/-!
The vector and root weight carriers of (D_5) have one and two nonzero
signed Cartesian coordinates, respectively. The Levi (A_2 \times A_1)
acts by the same four transpositions as on the spinor. All four rates
are arbitrary and strictly positive. The adjoint zero-weight occurrences
can be counted separately as Cartan directions.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5.Boson

inductive Entry
  | zero | plus | minus
  deriving DecidableEq, Repr

instance : Fintype Entry where
  elems := {.zero, .plus, .minus}
  complete x := by cases x <;> simp

def Entry.val : Entry → ℤ
  | .zero => 0
  | .plus => 1
  | .minus => -1

abbrev Cartesian := Fin 5 → Entry

private def nonzero (e : Entry) : ℕ := if e = .zero then 0 else 1

def supportSize (x : Cartesian) : ℕ :=
  nonzero (x 0) + nonzero (x 1) + nonzero (x 2) + nonzero (x 3) + nonzero (x 4)

abbrev Weight (k : ℕ) := {x : Cartesian // supportSize x = k}

abbrev VectorWeight := Weight 1

abbrev RootWeight := Weight 2

theorem weight_carrier_sizes :
    Fintype.card VectorWeight = 10 ∧ Fintype.card RootWeight = 40 := by
  decide

structure Signature where
  colourPlus : ℕ
  colourMinus : ℕ
  weakPlus : ℕ
  weakMinus : ℕ
  deriving DecidableEq, Repr

private def colourPort (i : Fin 3) : Fin 5 := ⟨i.val, i.isLt.trans (by decide)⟩

private def weakPort (i : Fin 2) : Fin 5 := ⟨3 + i.val, by have := i.isLt; omega⟩

private def matchEntry (e value : Entry) : ℕ := if value = e then 1 else 0

private def colourCounts (a : Fin 3 → Entry) : ℕ × ℕ :=
  let n e := matchEntry e (a 0) + matchEntry e (a 1) + matchEntry e (a 2)
  (n .plus, n .minus)

private def weakCounts (a : Fin 2 → Entry) : ℕ × ℕ :=
  let n e := matchEntry e (a 0) + matchEntry e (a 1)
  (n .plus, n .minus)

def signature (x : Cartesian) : Signature :=
  let c := colourCounts (x ∘ colourPort)
  let w := weakCounts (x ∘ weakPort)
  ⟨c.1, c.2, w.1, w.2⟩

def reflectCartesian (i : Fin 4) (x : Cartesian) : Cartesian := x ∘ portSwap i

section coordinateChecks

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem reflection_formula : ∀ (i : Fin 4) (x : Cartesian) (j : Fin 5),
    (reflectCartesian i x j).val = (x j).val -
      ((x (rootPorts i).1).val - (x (rootPorts i).2).val) * root i j := by
  decide

private theorem support_reflect : ∀ (i : Fin 4) (x : Cartesian),
    supportSize (reflectCartesian i x) = supportSize x := by
  decide

theorem signature_reflect : ∀ (i : Fin 4) (x : Cartesian),
    signature (reflectCartesian i x) = signature x := by
  decide

private theorem reflection_involutive : ∀ (i : Fin 4) (x : Cartesian),
    reflectCartesian i (reflectCartesian i x) = x := by
  decide

end coordinateChecks

def reflect {k : ℕ} (i : Fin 4) (x : Weight k) : Weight k :=
  ⟨reflectCartesian i x.1, (support_reflect i x.1).trans x.2⟩

def reflection {k : ℕ} (i : Fin 4) : Equiv.Perm (Weight k) where
  toFun := reflect i
  invFun := reflect i
  left_inv := fun x => Subtype.ext (reflection_involutive i x.1)
  right_inv := fun x => Subtype.ext (reflection_involutive i x.1)

noncomputable def walk (k : ℕ) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (Weight k) (Fin 4) where
  reflection := reflection
  involutive := fun i x => Subtype.ext (reflection_involutive i x.1)
  rate := rate
  nonneg := fun i => (pos i).le
  total_pos := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

private def firstColourMove {k : ℕ} (i : Fin 4) (x : Weight k) : Weight k :=
  if i = 3 then x else reflect i x

private def optionalMove {k : ℕ} (i : Fin 4) (use : Bool) (x : Weight k) : Weight k :=
  if use then reflect i x else x

private def route {k : ℕ} (i : Fin 4) (extra weak : Bool) (x : Weight k) : Weight k :=
  optionalMove 3 weak (optionalMove 0 extra (firstColourMove i x))

private def colourPerm (i : Fin 4) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 0 1
  else if i = 1 then Equiv.swap 1 2
  else if i = 2 then Equiv.swap 0 2
  else 1

private def colourRoute (i : Fin 4) (extra : Bool) (p : Fin 3) : Fin 3 :=
  colourPerm i (if extra then Equiv.swap 0 1 p else p)

private def weakRoute (swap : Bool) (p : Fin 2) : Fin 2 :=
  if swap then Equiv.swap 0 1 p else p

private def portRoute (i : Fin 4) (extra weak : Bool) (p : Fin 5) : Fin 5 :=
  let p := if weak then portSwap 3 p else p
  let p := if extra then portSwap 0 p else p
  if i = 3 then p else portSwap i p

private theorem route_apply {k : ℕ} (i : Fin 4) (extra weak : Bool) (x : Weight k) (p : Fin 5) :
    (route i extra weak x).1 p = x.1 (portRoute i extra weak p) := by
  cases extra <;> cases weak <;> by_cases hi : i = 3 <;>
    simp [route, optionalMove, firstColourMove, reflect, reflectCartesian, portRoute, hi]

private theorem route_colour_port : ∀ (i : Fin 4) (extra weak : Bool) (p : Fin 3),
    portRoute i extra weak (colourPort p) = colourPort (colourRoute i extra p) := by
  decide

private theorem route_weak_port : ∀ (i : Fin 4) (extra weak : Bool) (p : Fin 2),
    portRoute i extra weak (weakPort p) = weakPort (weakRoute weak p) := by
  decide

private theorem ports_covered : ∀ p : Fin 5,
    (∃ c : Fin 3, colourPort c = p) ∨ (∃ w : Fin 2, weakPort w = p) := by
  decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
private theorem colour_routes : ∀ a b : Fin 3 → Entry, colourCounts a = colourCounts b →
    ∃ (i : Fin 4) (extra : Bool), a ∘ colourRoute i extra = b := by
  decide

private theorem weak_routes : ∀ a b : Fin 2 → Entry, weakCounts a = weakCounts b →
    ∃ swap : Bool, a ∘ weakRoute swap = b := by
  decide

/-- Every permutation of the colour and weak ports is a word of these four
reflections. Within each block the lists have the same value multiplicities. -/
private theorem complete_routes {k : ℕ} (x y : Weight k) (h : signature x.1 = signature y.1) :
    ∃ (i : Fin 4) (extra weak : Bool), route i extra weak x = y := by
  have hc := congrArg (fun s : Signature => (s.colourPlus, s.colourMinus)) h
  have hw := congrArg (fun s : Signature => (s.weakPlus, s.weakMinus)) h
  obtain ⟨i, extra, he⟩ := colour_routes (x.1 ∘ colourPort) (y.1 ∘ colourPort) hc
  obtain ⟨weak, hs⟩ := weak_routes (x.1 ∘ weakPort) (y.1 ∘ weakPort) hw
  refine ⟨i, extra, weak, Subtype.ext (funext fun p => ?_)⟩
  rw [route_apply]
  obtain ⟨c, rfl⟩ | ⟨w, rfl⟩ := ports_covered p
  · rw [route_colour_port]
    exact congrFun he c
  · rw [route_weak_port]
    exact congrFun hs w

theorem communicates_iff_signature {k : ℕ} (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : Weight k) :
    (walk k rate pos).Communicates x y ↔ signature x.1 = signature y.1 := by
  let W := walk k rate pos
  rw [W.communicates_iff_reaches]
  constructor
  · exact W.reaches_preserves (fun z => signature z.1) (fun i _ z => signature_reflect i z.1)
  · intro h
    obtain ⟨i, e, w, rfl⟩ := complete_routes x y h
    have one (r : Fin 4) (a : Weight k) : W.Reaches a (reflect r a) :=
      W.reaches_append (W.reaches_self a) ((W.kernel_pos_iff _ _).2 ⟨r, pos r, rfl⟩)
    have opt (r : Fin 4) (b : Bool) (a : Weight k) : W.Reaches a (optionalMove r b a) := by
      cases b
      · exact W.reaches_self a
      · exact one r a
    have first : W.Reaches x (firstColourMove i x) := by
      unfold firstColourMove
      split
      · exact W.reaches_self x
      · exact one i x
    exact W.reaches_trans (W.reaches_trans first (opt 0 e _)) (opt 3 w _)

theorem vector_communicates_iff_signature (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : VectorWeight) :
    (walk 1 rate pos).Communicates x y ↔ signature x.1 = signature y.1 :=
  communicates_iff_signature rate pos x y

theorem root_communicates_iff_signature (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : RootWeight) :
    (walk 2 rate pos).Communicates x y ↔ signature x.1 = signature y.1 :=
  communicates_iff_signature rate pos x y

def colourSum (x : Cartesian) : ℤ := (x 0).val + (x 1).val + (x 2).val

def weakSum (x : Cartesian) : ℤ := (x 3).val + (x 4).val

/-- The integral versions of (Y), (B-L) and (Q), in units of (1/6),
(1/3) and (1/3) respectively. -/
def sixY (x : Cartesian) : ℤ := 2 * colourSum x - 3 * weakSum x

def threeBL (x : Cartesian) : ℤ := 2 * colourSum x

def threeQ (x : Cartesian) : ℤ := colourSum x - 3 * (x 4).val

inductive VectorSector
  | weakDoublet | conjugateWeakDoublet | colourPartner | conjugateColourPartner
  deriving DecidableEq, Repr

def vectorSector (x : VectorWeight) : VectorSector :=
  match signature x.1 with
  | ⟨0, 0, 1, 0⟩ => .weakDoublet
  | ⟨0, 0, 0, 1⟩ => .conjugateWeakDoublet
  | ⟨1, 0, 0, 0⟩ => .colourPartner
  | _ => .conjugateColourPartner

def VectorSector.size : VectorSector → ℕ
  | .weakDoublet | .conjugateWeakDoublet => 2
  | .colourPartner | .conjugateColourPartner => 3

def VectorSector.charges : VectorSector → ℤ × ℤ
  | .weakDoublet => (-3, 0)
  | .conjugateWeakDoublet => (3, 0)
  | .colourPartner => (2, 2)
  | .conjugateColourPartner => (-2, -2)

private def vectorSignature : VectorSector → Signature
  | .weakDoublet => ⟨0, 0, 1, 0⟩
  | .conjugateWeakDoublet => ⟨0, 0, 0, 1⟩
  | .colourPartner => ⟨1, 0, 0, 0⟩
  | .conjugateColourPartner => ⟨0, 1, 0, 0⟩

private theorem vector_signature_inverse : ∀ x : VectorWeight,
    vectorSignature (vectorSector x) = signature x.1 := by
  decide

private theorem vector_signatures (x y : VectorWeight) :
    signature x.1 = signature y.1 ↔ vectorSector x = vectorSector y := by
  constructor
  · intro h
    unfold vectorSector
    rw [h]
  · intro h
    rw [← vector_signature_inverse x, ← vector_signature_inverse y, h]

theorem vector_communicates_iff_sector (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : VectorWeight) :
    (walk 1 rate pos).Communicates x y ↔ vectorSector x = vectorSector y :=
  (vector_communicates_iff_signature rate pos x y).trans (vector_signatures x y)

theorem vector_sector_size (s : VectorSector) :
    (Finset.univ.filter fun x => vectorSector x = s).card = s.size := by
  cases s <;> decide

theorem vector_sector_charges : ∀ x : VectorWeight,
    (sixY x.1, threeBL x.1) = (vectorSector x).charges := by
  decide

inductive RootSector
  | gluon | weakCharged | su5X | su5XConjugate | flippedX | flippedXConjugate
  | quarkLepton | quarkLeptonConjugate | chargedSinglet | chargedSingletConjugate
  deriving DecidableEq, Repr

def rootSector (x : RootWeight) : RootSector :=
  match signature x.1 with
  | ⟨1, 1, 0, 0⟩ => .gluon
  | ⟨0, 0, 1, 1⟩ => .weakCharged
  | ⟨1, 0, 0, 1⟩ => .su5X
  | ⟨0, 1, 1, 0⟩ => .su5XConjugate
  | ⟨0, 1, 0, 1⟩ => .flippedX
  | ⟨1, 0, 1, 0⟩ => .flippedXConjugate
  | ⟨2, 0, 0, 0⟩ => .quarkLepton
  | ⟨0, 2, 0, 0⟩ => .quarkLeptonConjugate
  | ⟨0, 0, 2, 0⟩ => .chargedSinglet
  | _ => .chargedSingletConjugate

def RootSector.size : RootSector → ℕ
  | .gluon | .su5X | .su5XConjugate | .flippedX | .flippedXConjugate => 6
  | .weakCharged => 2
  | .quarkLepton | .quarkLeptonConjugate => 3
  | .chargedSinglet | .chargedSingletConjugate => 1

def RootSector.charges : RootSector → ℤ × ℤ
  | .gluon | .weakCharged => (0, 0)
  | .su5X => (5, 2)
  | .su5XConjugate => (-5, -2)
  | .flippedX => (1, -2)
  | .flippedXConjugate => (-1, 2)
  | .quarkLepton => (4, 4)
  | .quarkLeptonConjugate => (-4, -4)
  | .chargedSinglet => (-6, 0)
  | .chargedSingletConjugate => (6, 0)

def RootSector.electricCharges : RootSector → Finset ℤ
  | .gluon => {0}
  | .weakCharged => {-3, 3}
  | .su5X => {1, 4}
  | .su5XConjugate => {-1, -4}
  | .flippedX => {-1, 2}
  | .flippedXConjugate => {1, -2}
  | .quarkLepton => {2}
  | .quarkLeptonConjugate => {-2}
  | .chargedSinglet => {-3}
  | .chargedSingletConjugate => {3}

private def rootSignature : RootSector → Signature
  | .gluon => ⟨1, 1, 0, 0⟩
  | .weakCharged => ⟨0, 0, 1, 1⟩
  | .su5X => ⟨1, 0, 0, 1⟩
  | .su5XConjugate => ⟨0, 1, 1, 0⟩
  | .flippedX => ⟨0, 1, 0, 1⟩
  | .flippedXConjugate => ⟨1, 0, 1, 0⟩
  | .quarkLepton => ⟨2, 0, 0, 0⟩
  | .quarkLeptonConjugate => ⟨0, 2, 0, 0⟩
  | .chargedSinglet => ⟨0, 0, 2, 0⟩
  | .chargedSingletConjugate => ⟨0, 0, 0, 2⟩

private theorem root_signature_inverse : ∀ x : RootWeight,
    rootSignature (rootSector x) = signature x.1 := by
  decide

private theorem root_signatures (x y : RootWeight) :
    signature x.1 = signature y.1 ↔ rootSector x = rootSector y := by
  constructor
  · intro h
    unfold rootSector
    rw [h]
  · intro h
    rw [← root_signature_inverse x, ← root_signature_inverse y, h]

theorem root_communicates_iff_sector (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : RootWeight) :
    (walk 2 rate pos).Communicates x y ↔ rootSector x = rootSector y :=
  (root_communicates_iff_signature rate pos x y).trans (root_signatures x y)

theorem root_sector_size (s : RootSector) :
    (Finset.univ.filter fun x => rootSector x = s).card = s.size := by
  cases s <;> decide

theorem root_sector_charges : ∀ x : RootWeight,
    (sixY x.1, threeBL x.1) = (rootSector x).charges := by
  decide

theorem root_sector_electric_charges (s : RootSector) :
    ((Finset.univ.filter fun x : RootWeight => rootSector x = s).image
      (fun x => threeQ x.1)) = s.electricCharges := by
  cases s <;> decide

def RootSector.hasGaugeCounterpart : RootSector → Bool
  | .gluon | .weakCharged => true
  | _ => false

theorem gauge_root_iff_neutral_central_charges : ∀ x : RootWeight,
    (rootSector x).hasGaugeCounterpart = true ↔ sixY x.1 = 0 ∧ threeBL x.1 = 0 := by
  decide

theorem gauge_and_exotic_root_count :
    (Finset.univ.filter fun x : RootWeight => (rootSector x).hasGaugeCounterpart = true).card = 8 ∧
    (Finset.univ.filter fun x : RootWeight => (rootSector x).hasGaugeCounterpart = false).card = 32 := by
  decide

end MarkovScattering.ParticleD5.Boson
