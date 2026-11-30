import MarkovScattering.TraceKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Order of first-return clocks on a seven-class cycle

The two microscopic rules are uniform shifts by ±1 and ±2 on `Fin 7`.
This module checks their commutation and their distinct ordered products
after each rule is traced to the same three sites.
-/

namespace MarkovScattering.TraceHeckeOrder

open FiniteReturn
open scoped BigOperators

abbrev Site := Fin 7
abbrev Port := Fin 3

def stride (primeTwo : Bool) : Site := if primeTwo then 2 else 1

noncomputable def step (primeTwo : Bool) (x y : Site) : ℝ :=
  (if y = x + stride primeTwo then 1/2 else 0) +
  (if y = x - stride primeTwo then 1/2 else 0)

noncomputable def average (primeTwo : Bool) (x : Site) (f : Site → ℝ) : ℝ :=
  (f (x + stride primeTwo) + f (x - stride primeTwo)) / 2

theorem step_apply (primeTwo : Bool) (x : Site) (f : Site → ℝ) :
    (∑ y, step primeTwo x y * f y) = average primeTwo x f := by
  simp [step, average, add_mul, Finset.sum_add_distrib, ite_mul]
  ring

theorem microscopic_commute (x z : Site) :
    (∑ y, step false x y * step true y z) =
    ∑ y, step true x y * step false y z := by
  rw [step_apply, step_apply]
  simp only [average, step, stride, Bool.false_eq_true, if_false, if_true]
  rw [show x + 1 + 2 = x + 2 + 1 by abel,
    show x + 1 - 2 = x - 2 + 1 by abel,
    show x - 1 + 2 = x + 2 - 1 by abel,
    show x - 1 - 2 = x - 2 - 1 by abel]
  ring

private def distance (primeTwo : Bool) (x : Site) : ℕ :=
  if primeTwo then (4 * x.val) % 7 else x.val

private theorem distance_decreases : ∀ (primeTwo : Bool) (x : Site), x ≠ 0 →
    distance primeTwo (x - stride primeTwo) < distance primeTwo x := by decide +kernel

private theorem reaches_zero (primeTwo : Bool) (x : Site) :
    Relation.ReflTransGen (fun a b => 0 < step primeTwo a b) x 0 := by
  induction x using (measure (distance primeTwo)).wf.induction with
  | h x ih =>
    by_cases hx : x = 0
    · exact hx ▸ .refl
    · apply (ih (x - stride primeTwo) (distance_decreases primeTwo x hx)).head
      simp only [step]
      split <;> norm_num

noncomputable def walk (primeTwo : Bool) : RootedChain Site where
  P := step primeTwo
  mass := fun _ => 1
  root := 0
  nonneg x y := by unfold step; split <;> split <;> norm_num
  rowSum x := by simpa [average] using step_apply primeTwo x (fun _ => 1)
  positive _ := zero_lt_one
  stationary y := by
    cases primeTwo <;> fin_cases y <;>
      norm_num [step, stride, Fin.sum_univ_succ, Fin.add_def, Fin.sub_def, Fin.ext_iff]
  toRoot := reaches_zero primeTwo

def window : Finset Site := {0, 1, 3}

def port : Port → Site := ![0, 1, 3]

private theorem port_visible : ∀ p : Port, port p ∈ window := by decide +kernel

def visible (p : Port) : window := ⟨port p, port_visible p⟩

private def score (primeTwo : Bool) (x : Site) (p : Port) : ℕ :=
  (if primeTwo then
    ![![4,0,0], ![0,4,0], ![3,1,0], ![0,0,4], ![2,2,0], ![2,0,2], ![1,3,0]]
  else
    ![![4,0,0], ![0,4,0], ![0,2,2], ![0,0,4], ![1,0,3], ![2,0,2], ![3,0,1]]) x p

private noncomputable def potential (primeTwo : Bool) (p : Port) (x : Site) : ℝ :=
  (score primeTwo x p : ℝ) / 4

private theorem score_boundary : ∀ (primeTwo : Bool) (p : Port) (x : Site), x ∈ window →
    score primeTwo x p = if x = port p then 4 else 0 := by decide +kernel

private theorem score_harmonic : ∀ (primeTwo : Bool) (p : Port) (x : Site), x ∉ window →
    score primeTwo (x + stride primeTwo) p + score primeTwo (x - stride primeTwo) p =
      2 * score primeTwo x p := by decide +kernel

private theorem site_cases : ∀ x : Site,
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by decide +kernel

/-- On this window the hidden equations force a unique extension of the boundary data. -/
theorem dirichlet_unique (primeTwo : Bool) {f g : Site → ℝ}
    (boundary : ∀ x ∈ window, f x = g x)
    (hf : ∀ x ∉ window, f x = average primeTwo x f)
    (hg : ∀ x ∉ window, g x = average primeTwo x g) : f = g := by
  have h0 := boundary 0 (by decide)
  have h1 := boundary 1 (by decide)
  have h3 := boundary 3 (by decide)
  cases primeTwo
  · have equations (v : Site → ℝ) (hv : ∀ x ∉ window, v x = average false x v) :
        v 2 = (v 3 + v 1) / 2 ∧ v 4 = (v 5 + v 3) / 2 ∧
        v 5 = (v 6 + v 4) / 2 ∧ v 6 = (v 0 + v 5) / 2 :=
      ⟨hv 2 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide)⟩
    obtain ⟨f2, f4, f5, f6⟩ := equations f hf
    obtain ⟨g2, g4, g5, g6⟩ := equations g hg
    funext x
    rcases site_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith only [h0, h1, h3, f2, f4, f5, f6, g2, g4, g5, g6]
  · have equations (v : Site → ℝ) (hv : ∀ x ∉ window, v x = average true x v) :
        v 2 = (v 4 + v 0) / 2 ∧ v 4 = (v 6 + v 2) / 2 ∧
        v 5 = (v 0 + v 3) / 2 ∧ v 6 = (v 1 + v 4) / 2 :=
      ⟨hv 2 (by decide), hv 4 (by decide), hv 5 (by decide), hv 6 (by decide)⟩
    obtain ⟨f2, f4, f5, f6⟩ := equations f hf
    obtain ⟨g2, g4, g5, g6⟩ := equations g hg
    funext x
    rcases site_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith only [h0, h1, h3, f2, f4, f5, f6, g2, g4, g5, g6]

/-- The checked integer table is the actual first-hit probability in the generic API. -/
theorem hitting_eq (primeTwo : Bool) (p : Port) :
    (fun x => (walk primeTwo).hitting window x (visible p)) = potential primeTwo p := by
  apply dirichlet_unique primeTwo
  · intro x hx
    rw [(walk primeTwo).hitting_visible window x hx]
    change (if x = port p then (1 : ℝ) else 0) = (score primeTwo x p : ℝ) / 4
    rw [score_boundary _ _ _ hx]
    split <;> norm_num
  · intro x hx
    rw [(walk primeTwo).hitting_hidden window x hx]
    exact step_apply primeTwo x _
  · intro x hx
    have h : (score primeTwo (x + stride primeTwo) p : ℝ) +
        (score primeTwo (x - stride primeTwo) p : ℝ) =
          2 * (score primeTwo x p : ℝ) := by exact_mod_cast score_harmonic primeTwo p x hx
    unfold average potential
    linarith

noncomputable def trace (primeTwo : Bool) (i j : Port) : ℝ :=
  (walk primeTwo).traceKernel window (visible i) (visible j)

private def entryScore (primeTwo : Bool) (i j : Port) : ℕ :=
  (if primeTwo then ![![5,1,2], ![1,3,4], ![2,4,2]]
    else ![![3,4,1], ![4,2,2], ![1,2,5]]) i j

private theorem entry_score : ∀ (primeTwo : Bool) (i j : Port),
    score primeTwo (port i + stride primeTwo) j + score primeTwo (port i - stride primeTwo) j =
      entryScore primeTwo i j := by decide +kernel

theorem trace_entry (primeTwo : Bool) (i j : Port) :
    trace primeTwo i j = (entryScore primeTwo i j : ℝ) / 8 := by
  unfold trace RootedChain.traceKernel
  change (∑ y, step primeTwo (port i) y * (walk primeTwo).hitting window y (visible j)) = _
  rw [step_apply, hitting_eq]
  have h : (score primeTwo (port i + stride primeTwo) j : ℝ) +
      (score primeTwo (port i - stride primeTwo) j : ℝ) =
        (entryScore primeTwo i j : ℝ) := by exact_mod_cast entry_score primeTwo i j
  unfold average potential
  linarith

/-- Switching the rule after a visible return makes the two orders distinct. -/
theorem observed_order :
    (∑ j, trace false 0 j * trace true j 1) = (19/64 : ℝ) ∧
    (∑ j, trace true 0 j * trace false j 1) = (13/32 : ℝ) := by
  have product (a b : Bool) :
      (∑ j, trace a 0 j * trace b j 1) =
        ((∑ j, entryScore a 0 j * entryScore b j 1 : ℕ) : ℝ) / 64 := by
    simp only [trace_entry, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have forward : (∑ j, entryScore false 0 j * entryScore true j 1) = 19 := by decide +kernel
  have reverse : (∑ j, entryScore true 0 j * entryScore false j 1) = 26 := by decide +kernel
  norm_num [product, forward, reverse]

end MarkovScattering.TraceHeckeOrder
