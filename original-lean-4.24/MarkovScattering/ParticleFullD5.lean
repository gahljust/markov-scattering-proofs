import MarkovScattering.ParticlePhoton
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum

/-!
The ambient (D_5) spinor walk uses the 20 norm-two roots (e_i-e_j)
and (e_i+e_j) with (i<j). A plus root exchanges and negates the two
coordinates. The full graph is the halved five-cube.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5

abbrev RootPorts := {p : Fin 5 × Fin 5 // p.1 < p.2}

abbrev FullRoot := RootPorts × Bool

private theorem root_pair_count : Fintype.card RootPorts = 10 := by
  decide

theorem full_root_count : Fintype.card FullRoot = 20 := by
  decide

def fullReflectSigns (r : FullRoot) (x : Signs) (k : Fin 5) : Bool :=
  let a := r.1.1.1
  let b := r.1.1.2
  if k = a then Bool.xor (x b) r.2 else if k = b then Bool.xor (x a) r.2 else x k

def fullRoot (r : FullRoot) (k : Fin 5) : ℤ :=
  if k = r.1.1.1 then 1 else if k = r.1.1.2 then (if r.2 then 1 else -1) else 0

theorem full_reflection_formula : ∀ (r : FullRoot) (x : Signs) (k : Fin 5),
    twiceWeight (fullReflectSigns r x) k = twiceWeight x k -
      (twiceWeight x r.1.1.1 + (if r.2 then 1 else -1) * twiceWeight x r.1.1.2) *
        fullRoot r k := by
  decide

private theorem fullReflect_even : ∀ (r : FullRoot) (x : Spinor),
    EvenSigns (fullReflectSigns r x.1) := by
  decide

private theorem fullReflect_involutive : ∀ (r : FullRoot) (x : Signs),
    fullReflectSigns r (fullReflectSigns r x) = x := by
  decide

def fullReflect (r : FullRoot) (x : Spinor) : Spinor :=
  ⟨fullReflectSigns r x.1, fullReflect_even r x⟩

def fullReflection (r : FullRoot) : Equiv.Perm Spinor where
  toFun := fullReflect r
  invFun := fullReflect r
  left_inv := fun x => Subtype.ext (fullReflect_involutive r x.1)
  right_inv := fun x => Subtype.ext (fullReflect_involutive r x.1)

def fullWalk (rate : FullRoot → ℝ) (nonneg : ∀ r, 0 ≤ rate r)
    (total_pos : 0 < ∑ r, rate r) : ParticleWalk.Walk Spinor FullRoot where
  reflection := fullReflection
  involutive := fun r x => Subtype.ext (fullReflect_involutive r x.1)
  rate := rate
  nonneg := nonneg
  total_pos := total_pos

def hamming (x y : Spinor) : ℕ := (Finset.univ.filter fun k => x.1 k ≠ y.1 k).card

def fullMultiplicity (x y : Spinor) : ℕ :=
  (Finset.univ.filter fun r => fullReflect r x = y).card

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem full_multiplicity : ∀ x y : Spinor,
    fullMultiplicity x y = if x = y then 10 else if hamming x y = 2 then 1 else 0 := by
  decide

private def optionalMove (r : Option FullRoot) (x : Spinor) : Spinor :=
  match r with
  | none => x
  | some r => fullReflect r x

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem full_two_steps : ∀ x y : Spinor,
    ∃ r s : Option FullRoot, optionalMove s (optionalMove r x) = y := by
  decide

/-- With every root active, the full ambient spinor walk is irreducible. -/
theorem full_communicates (rate : FullRoot → ℝ) (pos : ∀ r, 0 < rate r)
    (total : 0 < ∑ r, rate r) (x y : Spinor) :
    (fullWalk rate (fun r => (pos r).le) total).Communicates x y := by
  let W := fullWalk rate (fun r => (pos r).le) total
  apply (W.communicates_iff_reaches x y).2
  obtain ⟨r, s, rfl⟩ := full_two_steps x y
  have oneStep (r : Option FullRoot) (a : Spinor) : W.Reaches a (optionalMove r a) := by
    cases r with
    | none => exact W.reaches_self a
    | some r =>
      exact W.reaches_append (W.reaches_self a)
        ((W.kernel_pos_iff _ _).2 ⟨r, pos r, rfl⟩)
  exact W.reaches_trans (oneStep r x) (oneStep s (optionalMove r x))

def uniformFullWalk : ParticleWalk.Walk Spinor FullRoot :=
  fullWalk (fun _ => 1) (fun _ => zero_le_one) (by norm_num [root_pair_count])

theorem full_uniform_apply (x : Spinor) (f : Spinor → ℝ) :
    ∑ y, uniformFullWalk.kernel x y * f y = (∑ r, f (fullReflect r x)) / 20 := by
  rw [uniformFullWalk.kernel_apply_eq_reflection_sum]
  norm_num [uniformFullWalk, fullWalk, fullReflection, root_pair_count]

private def rootColourSum (r : FullRoot) : ℤ := fullRoot r 0 + fullRoot r 1 + fullRoot r 2

def rootHypercharge (r : FullRoot) : ℤ := 2 * rootColourSum r - 3 * (fullRoot r 3 + fullRoot r 4)

def rootElectricCharge (r : FullRoot) : ℤ := rootColourSum r - 3 * fullRoot r 4

/-- The hypercharge observer retains exactly the three colour and one
weak difference-root reflections from the full ambient family. -/
theorem full_reflections_preserve_hypercharge : ∀ r : FullRoot,
    (∀ x : Spinor, sixHypercharge (fullReflect r x) = sixHypercharge x) ↔
      (r.2 = false ∧ (r.1.1.2.val < 3 ∨ 3 ≤ r.1.1.1.val)) := by
  decide

/-- The electric-charge observer retains exactly the three colour
difference-root reflections from the full ambient family. -/
theorem full_reflections_preserve_electric_charge : ∀ r : FullRoot,
    (∀ x : Spinor, sixElectricCharge (fullReflect r x) = sixElectricCharge x) ↔
      (r.2 = false ∧ r.1.1.2.val < 3) := by
  decide

theorem real_observer_root_counts :
    (Finset.univ.filter fun r : FullRoot => rootHypercharge r = 0).card = 4 ∧
    (Finset.univ.filter fun r : FullRoot => rootElectricCharge r = 0).card = 3 := by
  decide

theorem real_observer_root_criterion : ∀ r : FullRoot,
    ((∀ x : Spinor, sixHypercharge (fullReflect r x) = sixHypercharge x) ↔ rootHypercharge r = 0) ∧
    ((∀ x : Spinor, sixElectricCharge (fullReflect r x) = sixElectricCharge x) ↔ rootElectricCharge r = 0) := by
  decide

end MarkovScattering.ParticleD5
