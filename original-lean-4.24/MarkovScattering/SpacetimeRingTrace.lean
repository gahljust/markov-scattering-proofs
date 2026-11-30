import MarkovScattering.SpacetimeRingResistance
import MarkovScattering.TraceKernel

/-!
# Nonuniform trace of a ring chain

Retained sites are arbitrary strictly increasing integer lifts, with an
integer period matching the ring length. The actual first-hit law on the
window with the current site removed is computed by harmonic interpolation
between the two consecutive retained neighbors. The effective resistances
can vary across segments while their cyclic twist is unchanged.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators
open MarkovScattering.FiniteReturn

/-- A ring kernel described by positive conductances on its integer lift. -/
structure LiftedRing (n : ℕ) [NeZero n] where
  chain : RootedChain (ZMod n)
  conductance : ℤ → ℝ
  positive : ∀ t, 0 < conductance t
  twist : ℝ
  period : ∀ t, conductance (t + (n : ℤ)) = twist * conductance t
  kernel : ∀ (t : ℤ) (y : ZMod n), chain.P (t : ZMod n) y =
    (if y = (t + 1 : ℤ) then ringForward conductance t else 0) +
      (if y = (t - 1 : ℤ) then ringBackward conductance t else 0)

/-- Increasing retained lifts. One period of m retained sites covers n parent sites. -/
structure RingMarks (n m : ℕ) where
  site : ℤ → ℤ
  increasing : StrictMono site
  period : ∀ i j : ℤ, site (i + j * (m : ℤ)) = site i + j * (n : ℤ)

namespace RingMarks

variable {n m : ℕ} [NeZero n] (A : RingMarks n m)

def window : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter (fun y => ∃ j : ℤ, y = (A.site j : ZMod n))

def nextWindow (i : ℤ) : Finset (ZMod n) := A.window.erase (A.site i : ZMod n)

theorem mem_window_lift (t : ℤ) :
    (t : ZMod n) ∈ A.window ↔ ∃ j : ℤ, t = A.site j := by
  classical
  simp only [window, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (A.site j) t n).mp hj.symm
    refine ⟨j + k * (m : ℤ), ?_⟩
    rw [A.period, mul_comm k]
    linarith only [hk]
  · rintro ⟨j, rfl⟩
    exact ⟨j, rfl⟩

theorem marked_mem_window (i : ℤ) : (A.site i : ZMod n) ∈ A.window :=
  (A.mem_window_lift _).mpr ⟨i, rfl⟩

omit [NeZero n] in
theorem consecutive_span_le (hm : 2 ≤ m) (i : ℤ) :
    A.site (i + 1) - A.site (i - 1) ≤ (n : ℤ) := by
  have hidx : i + 1 ≤ i - 1 + (m : ℤ) := by omega
  have hp := A.period (i - 1) 1
  simp only [one_mul] at hp
  have h := A.increasing.monotone hidx
  omega

omit [NeZero n] in
theorem consecutive_span_lt (hm : 3 ≤ m) (i : ℤ) :
    A.site (i + 1) - A.site (i - 1) < (n : ℤ) := by
  have hidx : i + 1 < i - 1 + (m : ℤ) := by omega
  have hp := A.period (i - 1) 1
  simp only [one_mul] at hp
  have h := A.increasing hidx
  omega

omit [NeZero n] in
private theorem cast_ne_of_distance {a b : ℤ} (hab : a < b) (hd : b - a < (n : ℤ)) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  intro hab'
  have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) hd
    ((ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp hab')
  omega

omit [NeZero n] in
theorem left_ne_center (hm : 2 ≤ m) (i : ℤ) :
    (A.site (i - 1) : ZMod n) ≠ (A.site i : ZMod n) := by
  have h := A.consecutive_span_le hm i
  have hl : A.site (i - 1) < A.site i := A.increasing (by omega)
  have hr : A.site i < A.site (i + 1) := A.increasing (by omega)
  exact cast_ne_of_distance hl (by omega)

omit [NeZero n] in
theorem center_ne_right (hm : 2 ≤ m) (i : ℤ) :
    (A.site i : ZMod n) ≠ (A.site (i + 1) : ZMod n) := by
  have h := A.consecutive_span_le hm i
  have hl : A.site (i - 1) < A.site i := A.increasing (by omega)
  have hr : A.site i < A.site (i + 1) := A.increasing (by omega)
  exact cast_ne_of_distance hr (by omega)

omit [NeZero n] in
theorem left_ne_right (hm : 3 ≤ m) (i : ℤ) :
    (A.site (i - 1) : ZMod n) ≠ (A.site (i + 1) : ZMod n) :=
  cast_ne_of_distance (A.increasing (by omega)) (A.consecutive_span_lt hm i)

omit [NeZero n] in
/-- Two retained sites have one distinct destination, with both orientations
leading to the same site on the ring. -/
theorem two_site_alias (A : RingMarks n 2) (i : ℤ) :
    (A.site (i - 1) : ZMod n) = (A.site (i + 1) : ZMod n) := by
  have hp := A.period (i - 1) 1
  norm_num at hp
  rw [show i - 1 + 2 = i + 1 by omega] at hp
  rw [hp, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

def left (hm : 2 ≤ m) (i : ℤ) : A.nextWindow i :=
  ⟨(A.site (i - 1) : ZMod n), Finset.mem_erase.mpr
    ⟨A.left_ne_center hm i, A.marked_mem_window _⟩⟩

def right (hm : 2 ≤ m) (i : ℤ) : A.nextWindow i :=
  ⟨(A.site (i + 1) : ZMod n), Finset.mem_erase.mpr
    ⟨(A.center_ne_right hm i).symm, A.marked_mem_window _⟩⟩

theorem hidden_between_neighbors {i t : ℤ}
    (hl : A.site (i - 1) < t) (hr : t < A.site (i + 1)) :
    (t : ZMod n) ∉ A.nextWindow i := by
  intro ht
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ht
  obtain ⟨j, rfl⟩ := (A.mem_window_lift t).mp hm
  have hjl := A.increasing.lt_iff_lt.mp hl
  have hjr := A.increasing.lt_iff_lt.mp hr
  have hji : j = i := by omega
  exact hne (by rw [hji])

theorem hidden_between_consecutive {i t : ℤ} (hl : A.site i < t) (hr : t < A.site (i + 1)) :
    (t : ZMod n) ∉ A.window := by
  intro ht
  obtain ⟨j, rfl⟩ := (A.mem_window_lift t).mp ht
  have hjl := A.increasing.lt_iff_lt.mp hl
  have hjr := A.increasing.lt_iff_lt.mp hr
  omega

end RingMarks

namespace LiftedRing

variable {n m : ℕ} [NeZero n] (L : LiftedRing n) (A : RingMarks n m)

theorem apply_kernel (t : ℤ) (f : ZMod n → ℝ) :
    ∑ y : ZMod n, L.chain.P (t : ZMod n) y * f y =
      ringForward L.conductance t * f (t + 1 : ℤ) +
        ringBackward L.conductance t * f (t - 1 : ℤ) := by
  classical
  simp_rw [L.kernel, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp

theorem hitting_harmonic {B : Finset (ZMod n)} {a b : ℤ}
    (hidden : ∀ t, a < t → t < b → (t : ZMod n) ∉ B) (v : B) :
    RingHarmonic L.conductance a b (fun t => L.chain.hitting B (t : ZMod n) v) := by
  apply ringHarmonic_of_first_step L.positive
  intro t ht htb
  rw [L.chain.hitting_hidden B (t : ZMod n) (hidden t ht htb), L.apply_kernel]

def resistance (i : ℤ) : ℝ := ringResistance L.conductance (A.site i) (A.site (i + 1))

theorem resistance_pos (i : ℤ) : 0 < L.resistance A i :=
  ringResistance_pos L.positive (A.increasing (by omega))

theorem resistance_period (i : ℤ) :
    L.resistance A (i + (m : ℤ)) = L.twist⁻¹ * L.resistance A i := by
  have h₁ := A.period i 1
  have h₂ := A.period (i + 1) 1
  simp only [one_mul] at h₁ h₂
  unfold resistance
  rw [h₁, show i + (m : ℤ) + 1 = (i + 1) + (m : ℤ) by omega, h₂,
    ringResistance_shift L.period]

/-- First hit of a distinct observed site, erasing the start from the window. -/
def jump (i : ℤ) (v : A.nextWindow i) : ℝ :=
  L.chain.hitting (A.nextWindow i) (A.site i : ZMod n) v

/-- The full next-distinct-site law for arbitrary placements. The formula
also handles the two-site alias by adding the two endpoint contributions. -/
theorem jump_formula (hm : 2 ≤ m) (i : ℤ) (v : A.nextWindow i) :
    L.jump A i v =
      ((if v = A.left hm i then 1 else 0) * L.resistance A i +
       (if v = A.right hm i then 1 else 0) * L.resistance A (i - 1)) /
        (L.resistance A (i - 1) + L.resistance A i) := by
  classical
  let a := A.site (i - 1)
  let x := A.site i
  let b := A.site (i + 1)
  let g (t : ℤ) := L.chain.hitting (A.nextWindow i) (t : ZMod n) v
  have hax : a < x := A.increasing (by omega)
  have hxb : x < b := A.increasing (by omega)
  have hh : RingHarmonic L.conductance a b g :=
    L.hitting_harmonic (fun _ hl hr => A.hidden_between_neighbors hl hr) v
  have hs := ringHarmonic_eq L.positive (hax.trans hxb) hax.le hxb.le hh
  have hl : g a = if v = A.left hm i then 1 else 0 := by
    change L.chain.hitting (A.nextWindow i) (A.left hm i : ZMod n) v = _
    rw [L.chain.hitting_visible _ _ (A.left hm i).property v]
    simp only [← Subtype.coe_inj, RingMarks.left, eq_comm]
  have hr : g b = if v = A.right hm i then 1 else 0 := by
    change L.chain.hitting (A.nextWindow i) (A.right hm i : ZMod n) v = _
    rw [L.chain.hitting_visible _ _ (A.right hm i).property v]
    simp only [← Subtype.coe_inj, RingMarks.right, eq_comm]
  have hrl : ringResistance L.conductance a x = L.resistance A (i - 1) := by
    unfold resistance
    rw [sub_add_cancel]
  have hrr : ringResistance L.conductance x b = L.resistance A i := rfl
  have ht : 0 < L.resistance A (i - 1) + L.resistance A i :=
    add_pos (L.resistance_pos A _) (L.resistance_pos A _)
  change g x = _
  rw [hs, hl, hr, ringResistance_add L.conductance hax.le hxb.le, hrl, hrr]
  field_simp [ht.ne']
  ring

theorem jump_directional_odds (hm : 3 ≤ m) (i : ℤ) :
    L.jump A i (A.right (by omega) i) / L.jump A i (A.left (by omega) i) =
      L.resistance A (i - 1) / L.resistance A i := by
  have hne : A.left (by omega) i ≠ A.right (by omega) i :=
    fun h => A.left_ne_right hm i (congrArg Subtype.val h)
  have hpos : 0 < L.resistance A (i - 1) + L.resistance A i :=
    add_pos (L.resistance_pos A _) (L.resistance_pos A _)
  rw [L.jump_formula A (by omega), L.jump_formula A (by omega)]
  simp only [hne, Ne.symm hne, if_false, if_true, zero_mul, one_mul, zero_add, add_zero]
  exact div_div_div_cancel_right₀ hpos.ne' _ _

theorem jump_two_site (A : RingMarks n 2) (i : ℤ) :
    L.jump A i (A.right (by decide) i) = 1 := by
  have he : A.right (by decide) i = A.left (by decide) i :=
    Subtype.ext (A.two_site_alias i).symm
  rw [L.jump_formula A (by decide)]
  simp only [he, if_true, one_mul, add_comm (L.resistance A i)]
  exact div_self (add_pos (L.resistance_pos A _) (L.resistance_pos A _)).ne'

/-- The product of directional odds measured by the actual jump chain equals
the original ring's holonomy for every nonuniform retained window. -/
theorem jump_holonomy (hm : 3 ≤ m) :
    (∏ j ∈ Finset.range m,
      L.jump A (j : ℤ) (A.right (by omega) _) / L.jump A (j : ℤ) (A.left (by omega) _)) =
      ∏ j ∈ Finset.range n, ringForward L.conductance (j : ℤ) /
        ringBackward L.conductance (j : ℤ) := by
  have hp : 0 < L.twist := by
    have h := L.period 0
    have hp := L.positive (0 + (n : ℤ))
    rw [h] at hp
    exact pos_of_mul_pos_left hp (L.positive 0).le
  let f (j : ℕ) := (L.resistance A ((j : ℤ) - 1))⁻¹
  have hf (j : ℕ) : 0 < f j := inv_pos.mpr (L.resistance_pos A _)
  trans L.twist
  · calc
      _ = ∏ j ∈ Finset.range m, f (j + 1) / f j := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [L.jump_directional_odds A hm]
        unfold f
        push_cast
        rw [add_sub_cancel_right, inv_div_inv]
      _ = f m / f 0 := ring_odds_telescopes f hf m
      _ = L.twist := by
        have ht := L.resistance_period A (-1)
        have hR : 0 < L.resistance A (-1) := L.resistance_pos A _
        dsimp only [f]
        simp only [Nat.cast_zero, zero_sub]
        rw [show (m : ℤ) - 1 = -1 + (m : ℤ) by omega, ht]
        field_simp [hp.ne', hR.ne']
  · symm
    simpa only [zero_add] using ring_parent_holonomy L.positive n L.period 0

theorem directional_kernel_entries (hn : 3 ≤ n) (t : ℤ) :
    L.chain.P (t : ZMod n) ((t : ZMod n) + 1) = ringForward L.conductance t ∧
    L.chain.P (t : ZMod n) ((t : ZMod n) - 1) = ringBackward L.conductance t := by
  have h := cycleNeighbors_ne n hn (t : ZMod n)
  constructor <;> rw [L.kernel] <;> simp [h, h.symm]

/-- Both products are formed solely from transition probabilities of the
observed jump and original Markov chains. -/
theorem jump_holonomy_actual (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (∏ j ∈ Finset.range m,
      L.jump A (j : ℤ) (A.right (by omega) _) / L.jump A (j : ℤ) (A.left (by omega) _)) =
      ∏ j ∈ Finset.range n, L.chain.P ((j : ℤ) : ZMod n) (((j : ℤ) : ZMod n) + 1) /
        L.chain.P ((j : ℤ) : ZMod n) (((j : ℤ) : ZMod n) - 1) := by
  rw [L.jump_holonomy A hm]
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨h1, h2⟩ := L.directional_kernel_entries hn (j : ℤ)
  rw [h1, h2]

end LiftedRing

end

end MarkovScattering.Spacetime
