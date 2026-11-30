import MarkovScattering.SpacetimeRingTrace

/-!
# Holding and jump counts in the nonuniform ring trace

The positive-time trace counts visits that return to the starting retained
site. Its off-diagonal directional rates use the effective conductances
divided by the parent site's total incident conductance. Conditioning on
leaving removes that clock factor and gives the distinct-site first-hit law.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open MarkovScattering.FiniteReturn

namespace RingMarks

def observer {n m : ℕ} [NeZero n] (A : RingMarks n m) (i : ℤ) : A.window :=
  ⟨(A.site i : ZMod n), A.marked_mem_window i⟩

def includeNext {n m : ℕ} [NeZero n] (A : RingMarks n m) (i : ℤ)
    (v : A.nextWindow i) : A.window :=
  ⟨v.val, (Finset.mem_erase.mp v.property).2⟩

end RingMarks

namespace LiftedRing

variable {n m : ℕ} [NeZero n] (L : LiftedRing n) (A : RingMarks n m)

/-- Normalization of the parent transition at the retained starting site. -/
def incident (i : ℤ) : ℝ := L.conductance (A.site i) + L.conductance (A.site i - 1)

theorem incident_pos (i : ℤ) : 0 < L.incident A i :=
  add_pos (L.positive _) (L.positive _)

/-- Contributions to a positive-time observed visit from its first step
toward the left or toward the right. -/
def leftVisit (i : ℤ) : ℝ := 1 / (L.incident A i * L.resistance A (i - 1))

def rightVisit (i : ℤ) : ℝ := 1 / (L.incident A i * L.resistance A i)

theorem leftVisit_pos (i : ℤ) : 0 < L.leftVisit A i :=
  one_div_pos.mpr (mul_pos (L.incident_pos A _) (L.resistance_pos A _))

theorem rightVisit_pos (i : ℤ) : 0 < L.rightVisit A i :=
  one_div_pos.mpr (mul_pos (L.incident_pos A _) (L.resistance_pos A _))

/-- The actual positive-time trace, with the return-to-start weight explicit.
The two directional weights add if their target sites coincide. -/
theorem traceKernel_formula (i : ℤ) (v : A.window) :
    L.chain.traceKernel A.window (A.observer i) v =
      (if v = A.observer (i - 1) then L.leftVisit A i else 0) +
      (if v = A.observer (i + 1) then L.rightVisit A i else 0) +
      (if v = A.observer i then 1 - (L.leftVisit A i + L.rightVisit A i) else 0) := by
  classical
  let a := A.site (i - 1)
  let x := A.site i
  let b := A.site (i + 1)
  let g (t : ℤ) := L.chain.hitting A.window (t : ZMod n) v
  have hax : a < x := A.increasing (by omega)
  have hxb : x < b := A.increasing (by omega)
  have hright : RingHarmonic L.conductance x b g :=
    L.hitting_harmonic (fun _ ht hu => A.hidden_between_consecutive ht hu) v
  have hleft : RingHarmonic L.conductance a x g := by
    apply L.hitting_harmonic _ v
    intro t ht hu
    apply A.hidden_between_consecutive (i := i - 1) ht
    simpa only [sub_add_cancel] using hu
  have hsR := ringHarmonic_eq L.positive hxb (t := x + 1) (by omega) (by omega) hright
  have hsL := ringHarmonic_eq L.positive hax (t := x - 1) (by omega) (by omega) hleft
  have hR : ringResistance L.conductance x b = L.resistance A i := rfl
  have hL : ringResistance L.conductance a x = L.resistance A (i - 1) := by
    unfold resistance
    rw [sub_add_cancel]
  have hsplitL : ringResistance L.conductance a (x - 1) =
      L.resistance A (i - 1) - (L.conductance (x - 1))⁻¹ := by
    have hs := ringResistance_succ (c := L.conductance) (show a ≤ x - 1 by omega)
    rw [sub_add_cancel, hL] at hs
    linarith only [hs]
  rw [ringResistance_edge, hR] at hsR
  rw [hsplitL, hL] at hsL
  have hg (j : ℤ) : g (A.site j) = if v = A.observer j then 1 else 0 := by
    change L.chain.hitting A.window (A.site j : ZMod n) v = _
    rw [L.chain.hitting_visible _ _ (A.marked_mem_window j) v]
    simp only [← Subtype.coe_inj, RingMarks.observer, eq_comm]
  have hgroup :
      ringForward L.conductance x * g (x + 1) + ringBackward L.conductance x * g (x - 1) =
        g a * L.leftVisit A i + g b * L.rightVisit A i +
          g x * (1 - (L.leftVisit A i + L.rightVisit A i)) := by
    rw [hsR, hsL]
    let D := L.conductance x + L.conductance (x - 1)
    let Rl := L.resistance A (i - 1)
    let Rr := L.resistance A i
    have hD : D ≠ 0 := (add_pos (L.positive _) (L.positive _)).ne'
    have hl : Rl ≠ 0 := (L.resistance_pos A _).ne'
    have hr : Rr ≠ 0 := (L.resistance_pos A _).ne'
    change L.conductance x / D * (g x + (g b - g x) * (L.conductance x)⁻¹ / Rr) +
      L.conductance (x - 1) / D *
        (g a + (g x - g a) * (Rl - (L.conductance (x - 1))⁻¹) / Rl) =
      g a * (1 / (D * Rl)) + g b * (1 / (D * Rr)) +
        g x * (1 - (1 / (D * Rl) + 1 / (D * Rr)))
    field_simp [(L.positive x).ne', (L.positive (x - 1)).ne', hD, hl, hr]
    dsimp only [D]
    ring
  have heval : L.chain.traceKernel A.window (A.observer i) v =
    ringForward L.conductance x * g (x + 1) + ringBackward L.conductance x * g (x - 1) := by
    exact L.apply_kernel x (fun y => L.chain.hitting A.window y v)
  rw [heval, hgroup]
  change g (A.site (i - 1)) * _ + g (A.site (i + 1)) * _ + g (A.site i) * _ = _
  simp only [hg, ite_mul, one_mul, zero_mul]

/-- A trace step holding at the current site is discarded by the jump kernel. -/
theorem traceKernel_diagonal (hm : 2 ≤ m) (i : ℤ) :
    L.chain.traceKernel A.window (A.observer i) (A.observer i) =
      1 - (L.leftVisit A i + L.rightVisit A i) := by
  have hleft : A.observer i ≠ A.observer (i - 1) :=
    fun h => A.left_ne_center hm i (congrArg Subtype.val h).symm
  have hright : A.observer i ≠ A.observer (i + 1) :=
    fun h => A.center_ne_right hm i (congrArg Subtype.val h)
  rw [L.traceKernel_formula A i]
  simp only [hleft, hright, if_false, if_true, zero_add]

/-- Row renormalization by the non-holding probability recovers the actual
next-distinct-site first-hit law. -/
theorem traceKernel_condition_leave (hm : 2 ≤ m) (i : ℤ) (v : A.nextWindow i) :
    L.chain.traceKernel A.window (A.observer i) (A.includeNext i v) /
        (1 - L.chain.traceKernel A.window (A.observer i) (A.observer i)) =
      L.jump A i v := by
  have hcenter : A.includeNext i v ≠ A.observer i :=
    fun h => (Finset.mem_erase.mp v.property).1 (congrArg Subtype.val h)
  have hleft : A.includeNext i v = A.observer (i - 1) ↔ v = A.left hm i := by
    simp only [← Subtype.coe_inj, RingMarks.includeNext, RingMarks.observer, RingMarks.left]
  have hright : A.includeNext i v = A.observer (i + 1) ↔ v = A.right hm i := by
    simp only [← Subtype.coe_inj, RingMarks.includeNext, RingMarks.observer, RingMarks.right]
  rw [L.traceKernel_diagonal A hm, L.traceKernel_formula A i, L.jump_formula A hm i]
  simp only [hleft, hright, hcenter, if_false, add_zero, sub_sub_cancel]
  have hsum : 0 < L.resistance A (i - 1) + L.resistance A i :=
    add_pos (L.resistance_pos A _) (L.resistance_pos A _)
  have hvisit : 0 < L.leftVisit A i + L.rightVisit A i :=
    add_pos (L.leftVisit_pos A _) (L.rightVisit_pos A _)
  rw [div_eq_div_iff hvisit.ne' hsum.ne']
  unfold leftVisit rightVisit
  split_ifs <;>
    field_simp [(L.incident_pos A i).ne', (L.resistance_pos A i).ne',
      (L.resistance_pos A (i - 1)).ne'] <;> ring

/-- A return-to-start term occurs exactly when at least one neighboring
retained site is separated from the starting site by a hidden vertex. -/
theorem traceKernel_holding_pos_iff (hm : 2 ≤ m) (i : ℤ) :
    0 < L.chain.traceKernel A.window (A.observer i) (A.observer i) ↔
      A.site (i - 1) < A.site i - 1 ∨ A.site i + 1 < A.site (i + 1) := by
  let c := L.conductance
  let a := A.site (i - 1)
  let x := A.site i
  let b := A.site (i + 1)
  let Sleft := ringResistance c a (x - 1)
  let Sright := ringResistance c (x + 1) b
  have hax : a < x := A.increasing (by omega)
  have hxb : x < b := A.increasing (by omega)
  have hL : L.resistance A (i - 1) = Sleft + (c (x - 1))⁻¹ := by
    have h := ringResistance_succ (c := c) (show a ≤ x - 1 by omega)
    rw [sub_add_cancel] at h
    change ringResistance c a (A.site (i - 1 + 1)) = _
    rw [sub_add_cancel]
    exact h
  have hR : L.resistance A i = (c x)⁻¹ + Sright := by
    change ringResistance c x b = _
    rw [ringResistance_add c (show x ≤ x + 1 by omega) (show x + 1 ≤ b by omega),
      ringResistance_edge]
  have hform :
      1 - (L.leftVisit A i + L.rightVisit A i) =
        ringBackward c x * Sleft / L.resistance A (i - 1) +
        ringForward c x * Sright / L.resistance A i := by
    let D := c x + c (x - 1)
    let Rl := L.resistance A (i - 1)
    let Rr := L.resistance A i
    have hD : D ≠ 0 := (L.incident_pos A i).ne'
    have hl : Rl ≠ 0 := (L.resistance_pos A _).ne'
    have hr : Rr ≠ 0 := (L.resistance_pos A _).ne'
    change 1 - (1 / (D * Rl) + 1 / (D * Rr)) =
      (c (x - 1) / D) * Sleft / Rl + (c x / D) * Sright / Rr
    have hsl : Sleft = Rl - (c (x - 1))⁻¹ := by
      change Rl = Sleft + (c (x - 1))⁻¹ at hL
      linarith only [hL]
    have hsr : Sright = Rr - (c x)⁻¹ := by
      change Rr = (c x)⁻¹ + Sright at hR
      linarith only [hR]
    rw [hsl, hsr]
    have hcx : c x ≠ 0 := (L.positive x).ne'
    have hcp : c (x - 1) ≠ 0 := (L.positive (x - 1)).ne'
    field_simp [hcx, hcp, hD, hl, hr]
    dsimp only [D]
    ring
  rw [L.traceKernel_diagonal A hm, hform]
  change 0 < ringBackward c x * Sleft / L.resistance A (i - 1) +
      ringForward c x * Sright / L.resistance A i ↔ a < x - 1 ∨ x + 1 < b
  have hp : 0 < ringForward c x := by
    exact div_pos (L.positive _) (L.incident_pos A i)
  have hq : 0 < ringBackward c x := by
    exact div_pos (L.positive _) (L.incident_pos A i)
  have hl₀ : 0 ≤ Sleft := ringResistance_nonneg L.positive _ _
  have hr₀ : 0 ≤ Sright := ringResistance_nonneg L.positive _ _
  constructor
  · intro h
    by_contra! hgap
    have he1 : a = x - 1 := by omega
    have he2 : x + 1 = b := by omega
    have hzero1 : Sleft = 0 := by dsimp only [Sleft]; rw [he1, ringResistance_self]
    have hzero2 : Sright = 0 := by dsimp only [Sright]; rw [he2, ringResistance_self]
    simp [hzero1, hzero2] at h
  · rintro (h | h)
    · exact add_pos_of_pos_of_nonneg
        (div_pos (mul_pos hq (ringResistance_pos L.positive h)) (L.resistance_pos A _))
        (div_nonneg (mul_nonneg hp.le hr₀) (L.resistance_pos A _).le)
    · exact add_pos_of_nonneg_of_pos
        (div_nonneg (mul_nonneg hq.le hl₀) (L.resistance_pos A _).le)
        (div_pos (mul_pos hp (ringResistance_pos L.positive h)) (L.resistance_pos A _))

end LiftedRing

end

end MarkovScattering.Spacetime
