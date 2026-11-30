import MarkovScattering.ParticleRootMassPorts
import Mathlib.Data.Fintype.Prod

/-!
A seven-port state is a five-port sign vector (the internal ports of `ParticleD5`: three
colour ports, then the two weak ports, the neutral one at index 3) together with two frame
signs. The matter class is the set of states with an even total number of minus signs; the
hand is the parity of the number of minus frame signs.

This file proves, as finite statements about sign vectors:

* the lock: a state is in the matter class exactly when its hand equals the parity of its
  internal signs; the class has 64 states, 32 of each hand; the internal sign vectors of the
  even hand are the sixteen even ones and those of the other hand are their complements;
* the flip of the neutral weak port keeps colour, baryon-minus-lepton number and electric
  charge, and exchanges weights whose weak signs differ with those whose weak signs agree;
  the flip of any other single internal port changes colour or electric charge;
* on the sixteen even sign vectors, `ParticleRootMass.partner` is the complement of the
  flip at the neutral weak port;
* states with the same internal signs up to that flip form sixteen sets of four, two of each
  hand, with one colour count and one electric charge per set; the charges and colour counts
  are those of the up quark, down quark, electron, neutrino and their conjugates;
* in every set the electric charge and baryon-minus-lepton number agree on the two hands,
  while the weak count and the hypercharge-type count differ, and the hand is fixed by
  whether the two weak signs differ.
-/

namespace MarkovScattering.SevenPortMatter

open ParticleD5 ParticleRootMass

/-- A seven-port state: the five internal signs, then the two frame signs. -/
abbrev State := Signs × Bool × Bool

/-- Number of minus signs of a seven-port state. -/
def minusCount (s : State) : ℕ := colour s.1 + weak s.1 + minus s.2.1 + minus s.2.2

/-- The matter class: an even total number of minus signs. -/
def Matter (s : State) : Prop := minusCount s % 2 = 0

instance (s : State) : Decidable (Matter s) := inferInstanceAs (Decidable (minusCount s % 2 = 0))

/-- The hand: `true` when an odd number of frame signs is minus. -/
def hand (s : State) : Bool := xor s.2.1 s.2.2

/-- `true` when the internal sign vector has an odd number of minus signs. -/
def internalOdd (x : Signs) : Bool := decide (¬ EvenSigns x)

/-- The matter class as a finite set. -/
def matterStates : Finset State := Finset.univ.filter Matter

/-- Complement of every sign. -/
def compl (x : Signs) : Signs := fun i => !x i

/-- Flip of a single internal port. -/
def flipPort (k : Fin 5) (x : Signs) : Signs := fun i => if i = k then !x i else x i

set_option maxRecDepth 100000 in
/-- S2, the lock: a state is matter exactly when its hand equals its internal parity. -/
theorem matter_iff_hand : ∀ s : State, Matter s ↔ hand s = internalOdd s.1 := by
  decide

set_option maxRecDepth 100000 in
/-- S2: the class has 64 states, 32 of each hand. -/
theorem matter_card : matterStates.card = 64 := by decide

set_option maxRecDepth 100000 in
/-- S2: 32 states of each hand. -/
theorem matter_hand_card (h : Bool) : (matterStates.filter fun s => hand s = h).card = 32 := by
  cases h <;> decide

set_option maxRecDepth 100000 in
/-- S2: the internal vectors of the even hand are the sixteen even ones. -/
theorem internal_even_hand :
    (matterStates.filter fun s => hand s = false).image Prod.fst =
      Finset.univ.filter EvenSigns := by
  decide

set_option maxRecDepth 100000 in
/-- S2: the internal vectors of the other hand are the complements of the even ones. -/
theorem internal_odd_hand :
    (matterStates.filter fun s => hand s = true).image Prod.fst =
      (Finset.univ.filter EvenSigns).image compl := by
  decide

/-- S2: there are sixteen even sign vectors. -/
theorem even_card : (Finset.univ.filter EvenSigns).card = 16 := by decide

/-! ### The readings on five-port sign vectors

`ParticleD5.sixElectricCharge`, `sixHypercharge` and `threeBaryonMinusLepton` are defined on
the even vectors only; a single port flip leaves them, so the same formulas are read on all
sign vectors and identified with the originals on the even ones. -/

/-- Six times the electric charge on any sign vector (the formula of `sixElectricCharge`). -/
def chargeSix (x : Signs) : ℤ :=
  twiceWeight x 0 + twiceWeight x 1 + twiceWeight x 2 - 3 * twiceWeight x 4

/-- Three times baryon minus lepton number on any sign vector. -/
def baryonLepton (x : Signs) : ℤ := 3 - 2 * (colour x : ℤ)

/-- Six times the hypercharge-type reading on any sign vector. -/
def hyperSix (x : Signs) : ℤ := 3 * (weak x : ℤ) - 2 * (colour x : ℤ)

theorem chargeSix_spinor (x : Spinor) : chargeSix x.1 = sixElectricCharge x := rfl

theorem baryonLepton_spinor (x : Spinor) : baryonLepton x.1 = threeBaryonMinusLepton x := rfl

theorem hyperSix_spinor (x : Spinor) : hyperSix x.1 = sixHypercharge x := rfl

/-- Flip of the neutral weak port (index 3). -/
abbrev neutralFlip : Signs → Signs := flipPort 3

/-- S4: the flip of the neutral weak port keeps colour, B-L and the electric charge. -/
theorem neutralFlip_conserves : ∀ x : Signs,
    colour (neutralFlip x) = colour x ∧ baryonLepton (neutralFlip x) = baryonLepton x ∧
      chargeSix (neutralFlip x) = chargeSix x := by
  decide

/-- S4: the flip exchanges weights whose two weak signs differ with those whose two weak
signs agree. -/
theorem neutralFlip_exchanges_weak : ∀ x : Signs,
    (neutralFlip x 3 ≠ neutralFlip x 4 ↔ x 3 = x 4) ∧
      (neutralFlip x 3 = neutralFlip x 4 ↔ x 3 ≠ x 4) := by
  decide

/-- S4: among the five single-port flips, only the neutral weak port conserves both
colour and electric charge. -/
theorem flip_conserves_iff : ∀ (k : Fin 5) (x : Signs),
    (colour (flipPort k x) = colour x ∧ chargeSix (flipPort k x) = chargeSix x) ↔ k = 3 := by
  decide

/-- S4: the flip of the other weak port changes the electric charge. -/
theorem flip_weak_charged : ∀ x : Signs, chargeSix (flipPort 4 x) ≠ chargeSix x := by
  decide

/-- S4: the flip of a colour port changes the colour. -/
theorem flip_colour_changes : ∀ (k : Fin 3) (x : Signs),
    colour (flipPort (Fin.castLE (by omega) k) x) ≠ colour x := by
  decide

/-- S4 (neutral flip and the partner): the neutral weak flip followed by complementing all signs. -/
theorem partnerSigns_eq_compl_flip : ∀ x : Signs, partnerSigns x = compl (neutralFlip x) := by
  decide

/-- S4: relation to `ParticleRootMass.partner`: on the sixteen even vectors, `partner` is the
complement of the neutral weak flip. -/
theorem partner_eq_compl_flip (x : Spinor) : (partner x).1 = compl (neutralFlip x.1) :=
  partnerSigns_eq_compl_flip x.1

/-- Same set: equal internal signs up to a flip of the neutral weak port. -/
def SameSet (s t : State) : Prop := s.1 = t.1 ∨ s.1 = neutralFlip t.1

/-- The four signs that survive the neutral weak flip. -/
abbrev Key := Bool × Bool × Bool × Bool

def key (s : State) : Key := (s.1 0, s.1 1, s.1 2, s.1 4)

/-- S5: the sets are the fibres of `key`. -/
theorem sameSet_iff_key : ∀ s t : State, SameSet s t ↔ key s = key t := by
  have h : ∀ x y : Signs, (x = y ∨ x = neutralFlip y) ↔
      (x 0, x 1, x 2, x 4) = (y 0, y 1, y 2, y 4) := by decide
  intro s t
  exact h s.1 t.1

/-- S5: being in the same set is an equivalence relation. -/
theorem sameSet_equivalence : Equivalence SameSet :=
  ⟨fun s => (sameSet_iff_key s s).2 rfl,
    fun {s t} h => (sameSet_iff_key t s).2 ((sameSet_iff_key s t).1 h).symm,
    fun {s t u} h1 h2 => (sameSet_iff_key s u).2
      (((sameSet_iff_key s t).1 h1).trans ((sameSet_iff_key t u).1 h2))⟩

set_option maxRecDepth 100000 in
/-- S5: the 64 matter states fall into sixteen sets. -/
theorem sets_number : matterStates.image key = Finset.univ := by decide

set_option maxRecDepth 100000 in
/-- S5: each set has four states. -/
theorem set_card : ∀ k : Key, (matterStates.filter fun s => key s = k).card = 4 := by decide

set_option maxRecDepth 100000 in
/-- S5: each set has two states of each hand. -/
theorem set_hand_card : ∀ (k : Key) (h : Bool),
    (matterStates.filter fun s => key s = k ∧ hand s = h).card = 2 := by decide

/-- S5: one colour count, one electric charge (and one B-L) per set. -/
theorem set_readings : ∀ s t : State, SameSet s t →
    colour s.1 = colour t.1 ∧ chargeSix s.1 = chargeSix t.1 ∧
      baryonLepton s.1 = baryonLepton t.1 := by
  have h : ∀ x y : Signs, (x = y ∨ x = neutralFlip y) →
      colour x = colour y ∧ chargeSix x = chargeSix y ∧ baryonLepton x = baryonLepton y := by
    decide
  intro s t hst
  exact h s.1 t.1 hst

/-- The internal signs of the representative of a set, with the neutral weak sign `false`. -/
def repSigns (k : Key) : Signs := ![k.1, k.2.1, k.2.2.1, false, k.2.2.2]

/-- Colour count and six times the electric charge of the set with the given key. -/
def setReading (k : Key) : ℕ × ℤ := (colour (repSigns k), chargeSix (repSigns k))

set_option maxRecDepth 100000 in
/-- S5: the reading of a state is the reading of its set. -/
theorem reading_eq_setReading : ∀ s : State,
    (colour s.1, chargeSix s.1) = setReading (key s) := by decide

/-- Colour count and six times the electric charge of the up quark (three colours). -/
def upQuark : ℕ × ℤ := (1, 4)
/-- Down quark (three colours). -/
def downQuark : ℕ × ℤ := (1, -2)
/-- Electron. -/
def electron : ℕ × ℤ := (3, -6)
/-- Neutrino. -/
def neutrino : ℕ × ℤ := (3, 0)
/-- Conjugate of the up quark. -/
def antiUp : ℕ × ℤ := (2, -4)
/-- Conjugate of the down quark. -/
def antiDown : ℕ × ℤ := (2, 2)
/-- Conjugate of the electron. -/
def positron : ℕ × ℤ := (0, 6)
/-- Conjugate of the neutrino. -/
def antiNeutrino : ℕ × ℤ := (0, 0)

/-- S5: the multiset of (colour count, six times electric charge) over the sixteen sets. -/
theorem set_spectrum :
    (Finset.univ : Finset Key).val.map setReading =
      Multiset.replicate 3 upQuark + Multiset.replicate 3 downQuark + {electron} + {neutrino} +
      (Multiset.replicate 3 antiUp + Multiset.replicate 3 antiDown + {positron} +
        {antiNeutrino}) := by
  decide

theorem neutralFlip_involutive : ∀ x : Signs, neutralFlip (neutralFlip x) = x := by decide

/-- In one set, two matter states of different hands have internal signs related by the
neutral weak flip. -/
theorem other_hand_is_flip {s t : State} (hs : Matter s) (ht : Matter t) (h : SameSet s t)
    (hh : hand s ≠ hand t) : t.1 = neutralFlip s.1 := by
  rcases h with h | h
  · exact absurd (by rw [(matter_iff_hand s).1 hs, (matter_iff_hand t).1 ht, h]) hh
  · rw [h, neutralFlip_involutive]

/-- S10: electric charge and B-L (and the colour count) agree on the two hands of a set. -/
theorem hands_agree_charge {s t : State} (_ : Matter s) (_ : Matter t) (h : SameSet s t)
    (_ : hand s ≠ hand t) :
    chargeSix s.1 = chargeSix t.1 ∧ baryonLepton s.1 = baryonLepton t.1 ∧
      colour s.1 = colour t.1 :=
  let r := set_readings s t h
  ⟨r.2.1, r.2.2, r.1⟩

/-- Exact change of the weak count under the neutral weak flip, in the integer convention of
`ParticleD5.weak`; the hypercharge-type count `3 * weak - 2 * colour` changes by three times
as much. -/
theorem neutralFlip_weak_hyper : ∀ x : Signs,
    (weak (neutralFlip x) : ℤ) = weak x + (if x 3 then -1 else 1) ∧
      hyperSix (neutralFlip x) = hyperSix x + 3 * (if x 3 then -1 else 1) := by
  decide

/-- S10: the weak reading and the hypercharge-type reading differ between the two hands, by
exactly one and three units (the sign being that of the flipped neutral port). -/
theorem hands_differ_weak {s t : State} (hs : Matter s) (ht : Matter t) (h : SameSet s t)
    (hh : hand s ≠ hand t) :
    (weak t.1 : ℤ) = weak s.1 + (if s.1 3 then -1 else 1) ∧
      hyperSix t.1 = hyperSix s.1 + 3 * (if s.1 3 then -1 else 1) ∧
      weak t.1 ≠ weak s.1 ∧ hyperSix t.1 ≠ hyperSix s.1 := by
  rw [other_hand_is_flip hs ht h hh]
  have h1 := neutralFlip_weak_hyper s.1
  refine ⟨h1.1, h1.2, ?_, ?_⟩
  · intro e
    have := h1.1
    rw [e] at this
    split_ifs at this <;> omega
  · intro e
    have := h1.2
    rw [e] at this
    split_ifs at this <;> omega

set_option maxRecDepth 100000 in
/-- S10: a matter state has its weak signs differing exactly when its hand is
`decide (colour is even)`: the hand is fixed by the weak type and the colour parity. -/
theorem weak_differs_iff_hand : ∀ s : State, Matter s →
    (s.1 3 ≠ s.1 4 ↔ hand s = decide (colour s.1 % 2 = 0)) := by decide

/-- S10: within a set, two matter states have the same hand exactly when both have their weak
signs differing or both agreeing. -/
theorem same_hand_iff_same_weak_type : ∀ s t : State, Matter s → Matter t → SameSet s t →
    (hand s = hand t ↔ (s.1 3 ≠ s.1 4 ↔ t.1 3 ≠ t.1 4)) := by
  intro s t hs ht h
  have hc := (set_readings s t h).1
  rw [weak_differs_iff_hand s hs, weak_differs_iff_hand t ht, hc]
  cases hand s <;> cases hand t <;> cases decide (colour t.1 % 2 = 0) <;> simp

set_option maxRecDepth 100000 in
/-- S10: each set has two states with their weak signs differing and two with them agreeing. -/
theorem set_weak_type_card : ∀ k : Key,
    (matterStates.filter fun s => key s = k ∧ s.1 3 ≠ s.1 4).card = 2 ∧
    (matterStates.filter fun s => key s = k ∧ s.1 3 = s.1 4).card = 2 := by decide

end MarkovScattering.SevenPortMatter
