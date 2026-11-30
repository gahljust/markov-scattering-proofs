import MarkovScattering.ParticleFullD5
import Mathlib.Tactic.Ring

namespace MarkovScattering.ParticleD5.GaugeRates

open scoped BigOperators

/-- Attempting a reflection at a given root contributes to the exit rate
exactly when the reflection changes the current weight. -/
def moves (r : FullRoot) (x : Spinor) : ℕ :=
  if fullReflect r x = x then 0 else 1

theorem spinor_exit_rate (rate : FullRoot → ℝ) (nonneg : ∀ r, 0 ≤ rate r)
    (total : 0 < ∑ r, rate r) (x : Spinor) :
    ∑ y, (fullWalk rate nonneg total).kernel x y * (if y = x then 0 else 1) =
      (∑ r, rate r * (moves r x : ℝ)) / ∑ r, rate r := by
  rw [(fullWalk rate nonneg total).kernel_apply_eq_reflection_sum]
  change (∑ r, rate r * (if fullReflect r x = x then (0 : ℝ) else 1)) / ∑ r, rate r = _
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : fullReflect r x = x <;> simp [moves, h]

/-- A positive root's inner product with the weight (e_4) of the vector
carrier. Its magnitude is the reflection move indicator at that weight. -/
def vectorRate (r : FullRoot) : ℕ := (fullRoot r 3).natAbs

/-- Single-occurrence vector weight under the same signed coordinate swap. -/
def vectorImage (r : FullRoot) (j : Fin 5) : ℤ :=
  let a := r.1.1.1
  let b := r.1.1.2
  let weight (p : Fin 5) : ℤ := if p = 3 then 1 else 0
  let s : ℤ := if r.2 then -1 else 1
  if j = a then s * weight b else if j = b then s * weight a else weight j

theorem vectorRate_eq_move : ∀ r : FullRoot,
    vectorRate r = if vectorImage r = (fun j => if j = 3 then 1 else 0) then 0 else 1 := by
  decide

/-- The designated diagonal two-walker inputs, with both walkers at the
same half-spin weight. -/
def diagonalRate (r : FullRoot) (x : Spinor) : ℕ := 2 * moves r x

/-- Mark a mover by its position before erasing the position tag. Each of
the two alternatives is a distinct configuration whenever the root moves
the weight. The diagonal pair rule sums those two squared unit amplitudes. -/
def pairImage (r : FullRoot) (x : Spinor) (left : Bool) : Spinor × Spinor :=
  if left then (fullReflect r x, x) else (x, fullReflect r x)

theorem pair_images_distinct (r : FullRoot) (x : Spinor)
    (active : fullReflect r x ≠ x) : pairImage r x true ≠ pairImage r x false := by
  intro h
  exact active (congrArg Prod.fst h)

theorem diagonalRate_eq_count (r : FullRoot) (x : Spinor) :
    diagonalRate r x =
      (Finset.univ.filter fun left : Bool => pairImage r x left ≠ (x,x)).card := by
  by_cases h : fullReflect r x = x
  · simp [diagonalRate, moves, pairImage, h]
  · have changes : ∀ left, pairImage r x left ≠ (x,x) := by
      intro left
      cases left
      · exact fun he => h (congrArg Prod.snd he)
      · exact fun he => h (congrArg Prod.fst he)
    simp [diagonalRate, moves, h, changes]

inductive Sector
  | gluon | u | xFar | xNear | qFar | qNear | w | e
  deriving DecidableEq

/-- Conjugate signs are combined into a root pair. The port order is
three colour ports, then the fourth and fifth ports of the source. -/
def sector (r : FullRoot) : Sector :=
  let a := r.1.1.1.val
  let b := r.1.1.2.val
  if b < 3 then (if r.2 then .u else .gluon)
  else if a < 3 then
    if b = 4 then (if r.2 then .qFar else .xFar)
    else (if r.2 then .qNear else .xNear)
  else (if r.2 then .e else .w)

/-- Coordinates are unit response rates before the occupation and
reflection-weight factors are supplied. -/
def responses : Sector → ℕ × ℕ × ℕ
  | .gluon | .xFar => (0,0,0)
  | .u | .qFar => (0,2,2)
  | .xNear | .w => (1,0,2)
  | .qNear | .e => (1,2,0)

theorem reflection_response_table : ∀ r : FullRoot,
    (vectorRate r, diagonalRate r neutralPartner, diagonalRate r neutralLepton) =
      responses (sector r) := by
  decide

/-- The table counts positive roots, each representing the two signed roots. -/
def pairCount : Sector → ℕ
  | .gluon | .u | .xFar | .xNear | .qFar | .qNear => 3
  | .w | .e => 1

theorem positive_root_counts (s : Sector) :
    (Finset.univ.filter fun r => sector r = s).card = pairCount s := by
  cases s <;> decide

theorem total_root_response :
    (∑ r : FullRoot, vectorRate r) = 8 ∧
    (∑ r : FullRoot, diagonalRate r neutralPartner) = 20 ∧
    (∑ r : FullRoot, diagonalRate r neutralLepton) = 20 := by
  decide

end MarkovScattering.ParticleD5.GaugeRates
