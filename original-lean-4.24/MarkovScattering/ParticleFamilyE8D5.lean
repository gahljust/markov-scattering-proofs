import MarkovScattering.ParticleFamilyE8D5Data
import MarkovScattering.ParticleD5

/-! Restrict a 27 in the E8 → E6 × A2 family to D5. The result has
a singlet, a vector and a half-spin sector in every family. -/

namespace MarkovScattering.ParticleFamily.E8

open E8D5Data
open scoped BigOperators

/-- The E6 simple roots of Bourbaki indices 2–6 comprise D5. -/
def d5Generator (j : Fin 5) : Generator := Fin.castLE (by decide) j.succ

def d5Action (hand : Bool) (j : Fin 5) (x : Fin 27) : Fin 27 :=
  matterAction hand (d5Generator j) x

private theorem d5_involutive (hand : Bool) (j : Fin 5) :
    Function.Involutive (d5Action hand j) := by
  have h (b : Bool) : ∀ (i : Fin 5) (x : Fin 27), d5Action b i (d5Action b i x) = x := by
    cases b <;> decide
  exact h hand j

/-- Representatives 0, 1 and 2 correspond to singlet, vector, and spinor. -/
def branch (hand : Bool) (x : Fin 27) : Fin 3 :=
  Fin.ofNat 3 ((if hand then d5Label3 else d5Label2) x.val)

def spinGrad (hand : Bool) : ℤ := if hand then spinSign3 else spinSign2

private def depth (hand : Bool) (x : Fin 27) : ℕ :=
  (if hand then d5Depth3 else d5Depth2) x.val

private def next (hand : Bool) (x : Fin 27) : Fin 5 :=
  Fin.ofNat 5 ((if hand then d5Next3 else d5Next2) x.val)

private def seed (hand : Bool) (c : Fin 3) : Fin 27 :=
  Fin.ofNat 27 ((if hand then d5Seed3 else d5Seed2) c.val)

set_option maxRecDepth 5000 in
private def d5Certificate (hand : Bool) : ClassCertificate (d5Action hand) (branch hand) where
  representative := seed hand
  depth := depth hand
  nextMove := next hand
  preserves := by cases hand <;> decide
  depth_zero := by cases hand <;> decide
  descends := by cases hand <;> decide

def d5Walk (hand : Bool) (rate : Fin 5 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (Fin 27) (Fin 5) where
  reflection i := ⟨d5Action hand i, d5Action hand i, d5_involutive hand i, d5_involutive hand i⟩
  involutive := d5_involutive hand
  rate := rate
  nonneg i := (pos i).le
  total_pos := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

/-- With the A2 generators off, the D5 branches at a fixed family are exactly
the communicating classes, for every positive D5 rate assignment. -/
theorem d5_communicates_iff (hand : Bool) (rate : Fin 5 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : Fin 27) :
    (d5Walk hand rate pos).Communicates x y ↔ branch hand x = branch hand y :=
  (d5Certificate hand).communicates_iff (d5Walk hand rate pos) pos _ x y

def branchSize (hand : Bool) (c : Fin 3) : ℕ :=
  ((List.finRange 27).filter fun x => branch hand x == c).length

theorem branch_sizes : ∀ (hand : Bool) (c : Fin 3),
    branchSize hand c = (![1,10,16] : Fin 3 → ℕ) c := by decide

/-- Cartesian twice-weight read from the five D5 simple-root pairings.
The root order is (e₃+e₄, e₃−e₄, e₂−e₃, e₁−e₂, e₀−e₁). -/
def d5Cartesian (hand : Bool) (x : Fin 27) : Fin 5 → ℤ :=
  let p := matterPairingVector hand x
  let w3 := p 1 + p 2
  let w4 := p 1 - p 2
  let w2 := w3 + 2*p 3
  let w1 := w2 + 2*p 4
  let w0 := w1 + 2*p 5
  ![w0,w1,w2,w3,w4]

/-- Independent coordinate shape check for the singlet, vector and spinor. -/
theorem branch_shapes : ∀ (hand : Bool) (x : Fin 27),
    (branch hand x = 0 → d5Cartesian hand x = 0) ∧
    (branch hand x = 1 → ∃ j : Fin 5, ∃ b : Bool,
      d5Cartesian hand x = fun i => if i = j then (if b then 2 else -2) else 0) ∧
    (branch hand x = 2 → ∀ j, d5Cartesian hand x j = 1 ∨ d5Cartesian hand x j = -1) := by
  decide

/-- The spin sector has odd parity in the first 81 and even parity in the
second 81. Its charge conjugate uses the negative weight. -/
def spinBits (hand : Bool) (x : Fin 27) : ParticleD5.Signs :=
  fun i => spinGrad hand * d5Cartesian hand x i == -1

abbrev SpinBranch (hand : Bool) := {x : Fin 27 // branch hand x = 2}

private theorem spin_even : ∀ (hand : Bool) (x : Fin 27),
    branch hand x = 2 → ParticleD5.EvenSigns (spinBits hand x) := by
  decide

def spinWeight (hand : Bool) (x : SpinBranch hand) : ParticleD5.Spinor :=
  ⟨spinBits hand x, spin_even hand x x.2⟩

private def signIndex (s : ParticleD5.Signs) : ℕ :=
  (List.finRange 5).foldl (fun n i => n + (if s i then 2^i.val else 0)) 0

private def spinPreimage (hand : Bool) (s : ParticleD5.Signs) : Fin 27 :=
  Fin.ofNat 27 ((if hand then spinInverse3 else spinInverse2) (signIndex s))

private theorem spin_left : ∀ (hand : Bool) (x : Fin 27), branch hand x = 2 →
    spinPreimage hand (spinBits hand x) = x := by decide

private theorem spin_right : ∀ (hand : Bool) (s : ParticleD5.Spinor),
    branch hand (spinPreimage hand s.1) = 2 ∧ spinBits hand (spinPreimage hand s.1) = s.1 := by
  decide

/-- Each 16 is the explicit D5 even half-spin model, with charge conjugation
on the odd branch. No multiplicities are lost by the coordinate projection. -/
def spinEquiv (hand : Bool) : SpinBranch hand ≃ ParticleD5.Spinor where
  toFun := spinWeight hand
  invFun s := ⟨spinPreimage hand s.1, (spin_right hand s).1⟩
  left_inv x := Subtype.ext (spin_left hand x x.2)
  right_inv s := Subtype.ext (spin_right hand s).2

/-- The imported half-spin coordinate convention is the actual Cartesian
weight of this branch, up to the stated overall conjugation. -/
theorem spinEquiv_coordinates : ∀ (hand : Bool) (x : SpinBranch hand) (j : Fin 5),
    ParticleD5.twiceWeight (spinEquiv hand x).1 j = spinGrad hand * d5Cartesian hand x j := by
  decide

end MarkovScattering.ParticleFamily.E8
