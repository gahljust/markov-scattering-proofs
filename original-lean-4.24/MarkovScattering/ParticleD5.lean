import MarkovScattering.ParticleWalk
import Mathlib.Data.Fintype.Pi

/-!
The (D_5) half-spin weight set consists of sign vectors with an even
number of minus signs, divided by two. The Levi (A_2 \times A_1)
uses the coordinate transpositions (0 1), (1 2), (0 2), and (3 4).
The count in each block labels the resulting classes. This models the
chosen orbit and Levi, with arbitrary strictly positive reflection rates.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5

abbrev Signs := Fin 5 → Bool

/-- A true bit marks a minus sign. -/
def minus (b : Bool) : ℕ := if b then 1 else 0

def colour (x : Signs) : ℕ := minus (x 0) + minus (x 1) + minus (x 2)

def weak (x : Signs) : ℕ := minus (x 3) + minus (x 4)

def EvenSigns (x : Signs) : Prop := (colour x + weak x) % 2 = 0

instance (x : Signs) : Decidable (EvenSigns x) :=
  inferInstanceAs (Decidable ((colour x + weak x) % 2 = 0))

abbrev Spinor := {x : Signs // EvenSigns x}

/-- Ordered endpoints of the positive roots of the chosen Levi. -/
def rootPorts (i : Fin 4) : Fin 5 × Fin 5 :=
  if i = 0 then (0, 1)
  else if i = 1 then (1, 2)
  else if i = 2 then (0, 2)
  else (3, 4)

def portSwap (i : Fin 4) : Equiv.Perm (Fin 5) :=
  Equiv.swap (rootPorts i).1 (rootPorts i).2

def reflectSigns (i : Fin 4) (x : Signs) : Signs := x ∘ portSwap i

/-- Twice the Cartesian coordinates of a half-spin weight. -/
def twiceWeight (x : Signs) (k : Fin 5) : ℤ := if x k then -1 else 1

/-- Cartesian coordinates of the Levi root (e_a-e_b). -/
def root (i : Fin 4) (k : Fin 5) : ℤ :=
  if k = (rootPorts i).1 then 1
  else if k = (rootPorts i).2 then -1
  else 0

/-- The signed-coordinate permutation agrees with the norm-two root reflection
on the scaled weights. The difference of the two coordinates is the pairing
with the root. -/
theorem reflection_formula : ∀ (i : Fin 4) (x : Signs) (k : Fin 5),
    twiceWeight (reflectSigns i x) k = twiceWeight x k -
      (twiceWeight x (rootPorts i).1 - twiceWeight x (rootPorts i).2) * root i k := by
  decide

theorem counts_reflect : ∀ (i : Fin 4) (x : Signs),
    (colour (reflectSigns i x), weak (reflectSigns i x)) = (colour x, weak x) := by
  decide

private theorem reflectSigns_involutive : ∀ (i : Fin 4) (x : Signs),
    reflectSigns i (reflectSigns i x) = x := by
  decide

def reflect (i : Fin 4) (x : Spinor) : Spinor :=
  ⟨reflectSigns i x.1, by
    have h := counts_reflect i x.1
    unfold EvenSigns
    rw [show colour (reflectSigns i x.1) = colour x.1 from congrArg Prod.fst h,
      show weak (reflectSigns i x.1) = weak x.1 from congrArg Prod.snd h]
    exact x.2⟩

def reflection (i : Fin 4) : Equiv.Perm Spinor :=
  { toFun := reflect i
    invFun := reflect i
    left_inv := fun x => Subtype.ext (reflectSigns_involutive i x.1)
    right_inv := fun x => Subtype.ext (reflectSigns_involutive i x.1) }

noncomputable def weightedWalk (rate : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ rate i)
    (total_pos : 0 < ∑ i, rate i) : ParticleWalk.Walk Spinor (Fin 4) where
  reflection := reflection
  involutive := fun i x => Subtype.ext (reflectSigns_involutive i x.1)
  rate := rate
  nonneg := nonneg
  total_pos := total_pos

noncomputable def walk (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk Spinor (Fin 4) :=
  weightedWalk rate (fun i => (pos i).le)
    (Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty)

def counts (x : Spinor) : ℕ × ℕ := (colour x.1, weak x.1)

/-- At most one colour transposition and at most one weak transposition suffice. -/
def changeColour (i : Fin 4) (x : Spinor) : Spinor :=
  if i = 3 then x else reflect i x

def changeWeak (i : Bool) (x : Spinor) : Spinor :=
  if i then reflect 3 x else x

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem counts_complete : ∀ x y : Spinor, counts x = counts y →
    ∃ (i : Fin 4) (j : Bool), changeWeak j (changeColour i x) = y := by
  decide

variable (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)

private theorem reaches_reflect (i : Fin 4) (x : Spinor) :
    (walk rate pos).Reaches x (reflect i x) :=
  (walk rate pos).reaches_append ((walk rate pos).reaches_self x)
    (((walk rate pos).kernel_pos_iff _ _).2 ⟨i, pos i, rfl⟩)

theorem reaches_iff_counts (x y : Spinor) :
    (walk rate pos).Reaches x y ↔ counts x = counts y := by
  let W := walk rate pos
  constructor
  · exact W.reaches_preserves counts (fun i _ x => counts_reflect i x.1)
  · intro h
    obtain ⟨i, j, rfl⟩ := counts_complete x y h
    apply W.reaches_trans (y := changeColour i x)
    · unfold changeColour
      split
      · exact W.reaches_self x
      · exact reaches_reflect rate pos i x
    · cases j
      · exact W.reaches_self _
      · exact reaches_reflect rate pos 3 _

theorem communicates_iff_counts (x y : Spinor) :
    (walk rate pos).Communicates x y ↔ counts x = counts y := by
  exact ((walk rate pos).communicates_iff_reaches x y).trans (reaches_iff_counts rate pos x y)

/-- The two central charge coordinates in integral units. -/
def sixHypercharge (x : Spinor) : ℤ := 3 * (weak x.1 : ℤ) - 2 * (colour x.1 : ℤ)

def threeBaryonMinusLepton (x : Spinor) : ℤ := 3 - 2 * (colour x.1 : ℤ)

/-- The hypercharge and baryon-minus-lepton formulas written in twice-weight
coordinates. In the original coordinates these are
(Y=(x_0+x_1+x_2)/3-(x_3+x_4)/2) and
(B-L=2(x_0+x_1+x_2)/3). -/
theorem central_charge_formulas : ∀ x : Spinor,
    let colourSum := twiceWeight x.1 0 + twiceWeight x.1 1 + twiceWeight x.1 2
    let weakSum := twiceWeight x.1 3 + twiceWeight x.1 4
    2 * sixHypercharge x = 2 * colourSum - 3 * weakSum ∧
      threeBaryonMinusLepton x = colourSum := by
  decide

/-- The matter labels of the six classes in Theorem 6, Table 4.1. -/
inductive Matter where
  | quarkDoublet | antiUp | antiDown | leptonDoublet | positronType | neutrinoPartner
  deriving DecidableEq, Repr

def label (x : Spinor) : Matter :=
  match counts x with
  | (1, 1) => .quarkDoublet
  | (2, 0) => .antiUp
  | (2, 2) => .antiDown
  | (3, 1) => .leptonDoublet
  | (0, 2) => .positronType
  | _ => .neutrinoPartner

def classCounts : Matter → ℕ × ℕ
  | .quarkDoublet => (1, 1)
  | .antiUp => (2, 0)
  | .antiDown => (2, 2)
  | .leptonDoublet => (3, 1)
  | .positronType => (0, 2)
  | .neutrinoPartner => (0, 0)

theorem label_counts : ∀ x : Spinor, classCounts (label x) = counts x := by
  decide

theorem communicates_iff_label (x y : Spinor) :
    (walk rate pos).Communicates x y ↔ label x = label y := by
  rw [communicates_iff_counts]
  exact ⟨fun h => by unfold label; rw [h],
    fun h => (label_counts x).symm.trans ((congrArg classCounts h).trans (label_counts y))⟩

def classSize : Matter → ℕ
  | .quarkDoublet => 6
  | .antiUp | .antiDown => 3
  | .leptonDoublet => 2
  | .positronType | .neutrinoPartner => 1

def classCharges : Matter → ℤ × ℤ
  | .quarkDoublet => (1, 1)
  | .antiUp => (-4, -1)
  | .antiDown => (2, -1)
  | .leptonDoublet => (-3, -3)
  | .positronType => (6, 3)
  | .neutrinoPartner => (0, 3)

theorem label_charges : ∀ x : Spinor,
    (sixHypercharge x, threeBaryonMinusLepton x) = classCharges (label x) := by
  decide

theorem class_sizes (m : Matter) :
    (Finset.univ.filter fun x : Spinor => label x = m).card = classSize m := by
  cases m <;> decide

end MarkovScattering.ParticleD5
