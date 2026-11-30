import MarkovScattering.SevenPortClifford
import MarkovScattering.SevenPortMatter
import MarkovScattering.ParticleDiracLineWeyl

/-! Signed readout of the seven-port composite, on each matter fibre.

Clifford occupations are true on a plus bit. The SevenPortMatter key uses
true on a minus bit. The displayed signed permutation absorbs only a phase
from port 5; all fibres use the same physical axes and complex convention.
The momentum assignment and antisymmetric mass sign are the supplied
seven-port calibrations. This identifies the signed readout, with no
claim of equivalence of unsigned chains.
-/

namespace MarkovScattering.ParticleSevenPortLineBridge

open SevenPortMatter ParticleDiracLine Matrix
noncomputable section

def frameBits (i : Fin 4) : Bool × Bool := ![(false,false),(false,true),(true,false),(true,true)] i

def massBit (k : Key) (i : Fin 4) : Bool :=
  !(k.1 ^^ k.2.1 ^^ k.2.2.1 ^^ k.2.2.2 ^^ (frameBits i).1 ^^ (frameBits i).2)

def state (k : Key) (i : Fin 4) : State :=
  (![k.1,k.2.1,k.2.2.1,!massBit k i,k.2.2.2], (!(frameBits i).1, !(frameBits i).2))

def occupation (k : Key) (i : Fin 4) : Fin 7 → Bool :=
  ![!k.1,!k.2.1,!k.2.2.1,massBit k i,!k.2.2.2,(frameBits i).1,(frameBits i).2]

def flip (x : Fin 7 → Bool) (j : Fin 7) : Fin 7 → Bool := Function.update x j (!x j)

def framePort (r : Bool) : Fin 7 := if r then 6 else 5

def frameDestination (r : Bool) (i : Fin 4) : Fin 4 :=
  if r then ![1,0,3,2] i else ![2,3,0,1] i

def portSign (k : Key) : ℤ := if k.2.2.2 then 1 else -1

def rotationSign (i : Fin 4) : ℤ := if (frameBits i).1 then -1 else 1

def compositeSign (x : Fin 7 → Bool) (r : Bool) : ℤ :=
  SevenPortClifford.sgn ℤ x (framePort r) *
    SevenPortClifford.sgn ℤ (flip x (framePort r)) 3 * (if x 3 then -1 else 1)

set_option maxRecDepth 100000 in
theorem matter_state : ∀ (k : Key) (i : Fin 4), Matter (state k i) ∧ key (state k i) = k := by decide

set_option maxRecDepth 100000 in
theorem state_injective : ∀ (k : Key) (i j : Fin 4),
    frameBits i = frameBits j → state k i = state k j ∧ i = j := by decide

set_option maxRecDepth 100000 in
theorem composite_destination : ∀ (k : Key) (i : Fin 4) (r : Bool) (j : Fin 7),
    flip (flip (occupation k i) (framePort r)) 3 j =
      occupation k (frameDestination r i) j := by decide

set_option maxRecDepth 100000 in
theorem composite_sign : ∀ (k : Key) (i : Fin 4) (r : Bool),
    compositeSign (occupation k i) r = portSign k * (if r then rotationSign i else 1) := by decide

set_option maxRecDepth 100000 in
theorem fibre_exhaustive : ∀ s : State, Matter s → ∃ i : Fin 4, state (key s) i = s := by decide

def frameAmplitude (r : Bool) (b : Bool) (p : Momentum) : ℂ :=
  if r then (if b then -p 1 else p 1) + Complex.I*p 2
  else if b then p 0 + p 3 else p 0 - p 3

/-- A column first takes one frame flip and then the antisymmetric mass
flip. Both intermediate signs come from the seven-port Jordan–Wigner rule. -/
def observedSlash (k : Key) (p : Momentum) : SpinMatrix := fun x i =>
  (if x = frameDestination false i then
    (compositeSign (occupation k i) false : ℂ) *
      frameAmplitude false ((occupation k i) 5) p else 0) +
  (if x = frameDestination true i then
    (compositeSign (occupation k i) true : ℂ) *
      frameAmplitude true ((occupation k i) 6) p else 0)

/-- Weyl coordinates to the four matter states, in 00,01,10,11 frame order. -/
def weylToPort (k : Key) : SpinMatrix :=
  let s : ℂ := (portSign k : ℂ)
  !![-1,0,0,0; 0,0,0,s; 0,0,-s,0; 0,1,0,0]

theorem weylToPort_inverse (k : Key) :
    (weylToPort k)ᵀ * weylToPort k = 1 ∧ weylToPort k * (weylToPort k)ᵀ = 1 := by
  rcases h : k.2.2.2 with _|_
  all_goals
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [weylToPort,portSign,h,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
        Matrix.cons_val_two, Matrix.cons_val_three]

private theorem boost_occupation (k : Key) (i : Fin 4) : occupation k i 5 = (frameBits i).1 := rfl

private theorem rotation_occupation (k : Key) (i : Fin 4) : occupation k i 6 = (frameBits i).2 := rfl

set_option maxHeartbeats 1500000 in
theorem observedSlash_intertwines (k : Key) (p : Momentum) :
    observedSlash k p * weylToPort k = weylToPort k * weylSlash p := by
  rcases h : k.2.2.2 with _|_
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [observedSlash, composite_sign, weylToPort, portSign, h, weylSlash,
        Matrix.mul_apply, Fin.sum_univ_succ, frameAmplitude, boost_occupation, rotation_occupation, frameBits,
        frameDestination, rotationSign, Matrix.cons_val_two, Matrix.cons_val_three,
        Fin.ext_iff, Fin.val_natCast] <;> ring

def diracToPort (k : Key) : SpinMatrix := weylToPort k * toWeyl

theorem observedSlash_dirac (k : Key) (p : Momentum) :
    observedSlash k p * diracToPort k = diracToPort k * slash p := by
  unfold diracToPort
  rw [← mul_assoc, observedSlash_intertwines, mul_assoc, weylSlash_eq,
    mul_assoc (toWeyl * slash p), fromWeyl_toWeyl, mul_one, ← mul_assoc]

/-- An observed free line, with the same mass and the same scalar pole. -/
def observedPropagator (k : Key) (p : Momentum) (m : ℂ) : SpinMatrix :=
  (virtuality p m)⁻¹ • (observedSlash k p + m • 1)

theorem observedPropagator_dirac (k : Key) (p : Momentum) (m : ℂ) :
    observedPropagator k p m * diracToPort k = diracToPort k * freePropagator p m := by
  simp [observedPropagator, freePropagator, freeNumerator, Matrix.add_mul, Matrix.mul_add, observedSlash_dirac]

theorem observedVertex_dirac (k : Key) (q : ℂ) (ε : Momentum) :
    (q • observedSlash k ε) * diracToPort k = diracToPort k * (q • slash ε) := by
  rw [Matrix.smul_mul, observedSlash_dirac, Matrix.mul_smul]
abbrev FullState := Fin 7 → Bool
abbrev FullOperator := Module.End ℂ (FullState → ℂ)

def fullFlip (a : Fin 7) (up down : ℂ) : FullOperator :=
  up • SevenPortClifford.raise a + down • SevenPortClifford.lower a

def delta (x : FullState) : FullState → ℂ := fun y => if y = x then 1 else 0

theorem flip_involutive (a : Fin 7) : Function.Involutive (fun x : FullState => flip x a) := by
  intro x
  funext b
  by_cases h : b = a
  · subst b
    simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem fullFlip_delta (a : Fin 7) (up down : ℂ) (x : FullState) :
    fullFlip a up down (delta x) =
      (SevenPortClifford.sgn ℂ x a * (if x a then down else up)) • delta (flip x a) := by
  classical
  ext y
  have he : flip y a = x ↔ y = flip x a :=
    (flip_involutive a).eq_iff
  have hs : SevenPortClifford.sgn ℂ (flip x a) a = SevenPortClifford.sgn ℂ x a :=
    SevenPortClifford.sgn_update_self x a _
  have hs₀ (hy : y a = false) : Function.update y a true = flip y a := by simp [flip,hy]
  have hs₁ (hy : y a = true) : Function.update y a false = flip y a := by simp [flip,hy]
  unfold fullFlip
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    SevenPortClifford.raise_apply, SevenPortClifford.lower_apply, delta]
  cases hy : y a
  · simp only [hs₀ hy, he]
    by_cases h : y = flip x a
    · have hx : x a = true := by simpa [flip] using (congrArg (fun t : FullState => t a) h).symm.trans hy
      simp [h,hx,hs,mul_comm]
    · simp [h]
  · simp only [hs₁ hy, he]
    by_cases h : y = flip x a
    · have hx : x a = false := by simpa [flip] using (congrArg (fun t : FullState => t a) h).symm.trans hy
      simp [h,hx,hs,mul_comm]
    · simp [h]

/-- The directed mass flip squares to minus the identity on every seven-port
basis state. Thus multiplying the frame-plus-mass equation on the left by
the mass flip contributes the scalar term `-m` on each matter fibre. -/
theorem massFlip_sq_delta (x : FullState) :
    fullFlip 3 1 (-1) (fullFlip 3 1 (-1) (delta x)) = -delta x := by
  rw [fullFlip_delta, map_smul, fullFlip_delta, smul_smul, show flip (flip x 3) 3 = x from flip_involutive 3 x]
  have hs : SevenPortClifford.sgn ℂ (flip x 3) 3 = SevenPortClifford.sgn ℂ x 3 :=
    SevenPortClifford.sgn_update_self x _ _
  have hb : flip x 3 3 = !x 3 := by simp [flip]
  rw [hs, hb]
  have hm := SevenPortClifford.sgn_mul_self (R := ℂ) x 3
  have hc :
      SevenPortClifford.sgn ℂ x 3 * (if x 3 then -1 else 1) *
          (SevenPortClifford.sgn ℂ x 3 * (if !x 3 then -1 else 1)) = -1 := by
    cases x 3 <;> simp [hm]
  rw [hc, neg_one_smul]

/-- The actual mass flip applied after one actual frame flip to a seven-port
delta state, before restricting to the four-dimensional matter fibre. -/
def fullComposite (r : Bool) (p : Momentum) : FullOperator :=
  fullFlip 3 1 (-1) * fullFlip (framePort r) (frameAmplitude r false p) (frameAmplitude r true p)

theorem fullComposite_delta (k : Key) (i : Fin 4) (r : Bool) (p : Momentum) :
    fullComposite r p (delta (occupation k i)) =
      ((compositeSign (occupation k i) r : ℂ) *
        frameAmplitude r (occupation k i (framePort r)) p) •
      delta (occupation k (frameDestination r i)) := by
  classical
  unfold fullComposite
  rw [Module.End.mul_apply, fullFlip_delta, map_smul, fullFlip_delta, smul_smul]
  have hd : flip (flip (occupation k i) (framePort r)) 3 = occupation k (frameDestination r i) :=
    funext (composite_destination k i r)
  rw [hd]
  have hb : flip (occupation k i) (framePort r) 3 = occupation k i 3 := by
    cases r <;> simp [flip, framePort]
  rw [hb]
  congr 1
  have hcast (x : FullState) (a : Fin 7) :
      (SevenPortClifford.sgn ℤ x a : ℂ) = SevenPortClifford.sgn ℂ x a := by
    unfold SevenPortClifford.sgn
    push_cast
    rfl
  unfold compositeSign
  push_cast
  rw [hcast,hcast]
  cases occupation k i (framePort r) <;> cases occupation k i 3 <;>
    simp only [Bool.false_eq_true, if_false, if_true] <;> ring


theorem occupation_injective (k : Key) : Function.Injective (occupation k) := by
  intro i j h
  have h₁ := congrFun h (5 : Fin 7)
  have h₂ := congrFun h (6 : Fin 7)
  exact (state_injective k i j (Prod.ext h₁ h₂)).2

/-- The observed matrix is exactly the restriction of both full composite
Clifford moves, with no phenomenological entries supplied separately. -/
theorem observedSlash_actual (k : Key) (p : Momentum) (x i : Fin 4) :
    observedSlash k p x i =
      ((fullComposite false p + fullComposite true p) (delta (occupation k i))) (occupation k x) := by
  classical
  simp only [LinearMap.add_apply, Pi.add_apply, fullComposite_delta, Pi.smul_apply, smul_eq_mul,
    delta, (occupation_injective k).eq_iff]
  unfold observedSlash
  change _ = ((compositeSign (occupation k i) false : ℂ) *
     frameAmplitude false ((occupation k i) 5) p) * (if x = frameDestination false i then 1 else 0) +
    ((compositeSign (occupation k i) true : ℂ) *
     frameAmplitude true ((occupation k i) 6) p) * (if x = frameDestination true i then 1 else 0)
  split_ifs <;> simp

/-- S3 frame plus antisymmetric mass, left-multiplied by the same mass
flip. This is a restriction to one even-minus fibre of actual port states. -/
def fullKinetic (p : Momentum) (m : ℂ) : FullOperator :=
  fullFlip 3 1 (-1) *
    (fullFlip (framePort false) (frameAmplitude false false p) (frameAmplitude false true p) +
      fullFlip (framePort true) (frameAmplitude true false p) (frameAmplitude true true p) +
      m • fullFlip 3 1 (-1))

theorem observedKinetic_actual (k : Key) (p : Momentum) (m : ℂ) (x i : Fin 4) :
    (observedSlash k p - m • 1) x i =
      fullKinetic p m (delta (occupation k i)) (occupation k x) := by
  rw [Matrix.sub_apply, observedSlash_actual, Matrix.smul_apply, Matrix.one_apply, fullKinetic,
    Module.End.mul_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, massFlip_sq_delta]
  change _ = ((fullComposite false p (delta (occupation k i)) +
    fullComposite true p (delta (occupation k i))) +
    m • (-delta (occupation k i))) (occupation k x)
  simp [(occupation_injective k).eq_iff,delta,sub_eq_add_neg]

def portToDirac (k : Key) : SpinMatrix := fromWeyl * (weylToPort k)ᵀ

theorem diracToPort_rightInverse (k : Key) : diracToPort k * portToDirac k = 1 := by
  unfold diracToPort portToDirac
  rw [mul_assoc, ← mul_assoc toWeyl, toWeyl_fromWeyl, one_mul, (weylToPort_inverse k).2]

theorem observedKinetic_dirac (k : Key) (p : Momentum) (m : ℂ) :
    (observedSlash k p - m • 1) * diracToPort k = diracToPort k * freeKinetic p m := by
  simp [freeKinetic, Matrix.sub_mul, Matrix.mul_sub, observedSlash_dirac]

theorem observedKinetic_mul_propagator (k : Key) (p : Momentum) (m : ℂ)
    (h : virtuality p m ≠ 0) :
    (observedSlash k p - m • 1) * observedPropagator k p m = 1 := by
  have hW : (observedSlash k p - m • 1) * observedPropagator k p m * diracToPort k
      = diracToPort k := by
    rw [mul_assoc, observedPropagator_dirac, ← mul_assoc, observedKinetic_dirac, mul_assoc,
      (freePropagator_inverse p m h).1, mul_one]
  have he := congrArg (fun M : SpinMatrix => M * portToDirac k) hW
  change ((observedSlash k p - m • 1) * observedPropagator k p m * diracToPort k) * portToDirac k =
    diracToPort k * portToDirac k at he
  rwa [mul_assoc ((observedSlash k p - m • 1) * observedPropagator k p m),
    diracToPort_rightInverse, mul_one] at he

end
end MarkovScattering.ParticleSevenPortLineBridge
