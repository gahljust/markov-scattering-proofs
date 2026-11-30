import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Basic

/-! Local observable character covariance forces exact charge-flow zeros and
determines the channel that can propagate through a two-vertex contraction. -/

namespace MarkovScattering.InteractionSymmetry

open scoped BigOperators

variable {G K S : Type*} [AddMonoid G] [CommRing K] [IsDomain K]

/-- The characters are the available multiplicative probes on additive charges. -/
structure ChargeProbes (S G K : Type*) [AddMonoid G] [CommRing K] where
  read : S → G → K
  add_read : ∀ s a b, read s (a+b) = read s a * read s b
  separate : ∀ ⦃a b⦄, (∀ s, read s a = read s b) → a = b

def ChargeSelected (V : G → G → G → K) : Prop :=
  ∀ a b c, c ≠ a+b → V a b c = 0

def ChargeCovariant (C : ChargeProbes S G K) (V : G → G → G → K) : Prop :=
  ∀ s a b c, C.read s c * V a b c = C.read s a * C.read s b * V a b c

/-- Observable multiplicative covariance and charge selection are equivalent
when the installed family of probes separates the charges. -/
theorem chargeCovariant_iff_selected (C : ChargeProbes S G K) (V : G → G → G → K) :
    ChargeCovariant C V ↔ ChargeSelected V := by
  constructor
  · intro h a b c hc
    by_contra hn
    apply hc
    apply C.separate
    intro s
    rw [C.add_read]
    exact mul_right_cancel₀ hn (h s a b c)
  · intro h s a b c
    by_cases hc : c = a+b
    · simp [hc, C.add_read]
    · simp [h a b c hc]

section Cut

variable [Fintype G] [DecidableEq G]

def selectCharge (V : G → G → G → K) (a b c : G) : K :=
  if c = a+b then V a b c else 0

omit [IsDomain K] [Fintype G] in
theorem selectCharge_idempotent (V : G → G → G → K) :
    selectCharge (selectCharge V) = selectCharge V := by
  funext a b c
  unfold selectCharge
  split <;> simp_all

omit [IsDomain K] [Fintype G] in
/-- Being fixed by the charge projector is exactly the selection rule. -/
theorem selectCharge_eq_self (V : G → G → G → K) :
    selectCharge V = V ↔ ChargeSelected V := by
  constructor
  · intro h a b c hc
    have he := congrFun (congrFun (congrFun h a) b) c
    simpa only [selectCharge, if_neg hc, eq_comm] using he
  · intro h
    funext a b c
    by_cases hc : c = a+b
    · simp [selectCharge, hc]
    · simp [selectCharge, hc, h a b c hc]

def contractCharge (L R : G → G → G → K) (propagator : G → K) (a b c d : G) : K :=
  ∑ q, L a b q * propagator q * R q c d

omit [DecidableEq G] in
/-- The channel charge is recovered without a vertex-table input. Only the
allowed charge term survives, with independent left and right couplings. -/
theorem contractCharge_factor (L R : G → G → G → K) (hL : ChargeSelected L)
    (propagator : G → K) (a b c d : G) :
    contractCharge L R propagator a b c d =
      L a b (a+b) * propagator (a+b) * R (a+b) c d := by
  unfold contractCharge
  apply Finset.sum_eq_single (a+b)
  · intro q _ hq
    simp [hL a b q hq]
  · simp

omit [DecidableEq G] in
theorem contractCharge_selected (L R : G → G → G → K) (hL : ChargeSelected L)
    (hR : ChargeSelected R) (propagator : G → K) (a b c d : G)
    (hd : d ≠ a+b+c) : contractCharge L R propagator a b c d = 0 := by
  rw [contractCharge_factor L R hL, hR (a+b) c d hd, mul_zero]

/-- From covariance of both local vertices the cut passes a single charge,
and the exterior total charge is conserved. -/
theorem covariant_contractCharge (C : ChargeProbes S G K) (L R : G → G → G → K)
    (hL : ChargeCovariant C L) (hR : ChargeCovariant C R) (propagator : G → K)
    (a b c d : G) :
    contractCharge L R propagator a b c d =
      if d = a+b+c then L a b (a+b) * propagator (a+b) * R (a+b) c d else 0 := by
  have hL' := (chargeCovariant_iff_selected C L).mp hL
  have hR' := (chargeCovariant_iff_selected C R).mp hR
  by_cases hd : d = a+b+c
  · simp [hd, contractCharge_factor L R hL']
  · simp [hd, contractCharge_selected L R hL' hR' propagator _ _ _ _ hd]

end Cut
end MarkovScattering.InteractionSymmetry
