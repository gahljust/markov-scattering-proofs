import MarkovScattering.ParticleCubeTrace

/-! Translation equivariance of the uniform seven-port return law. -/

namespace MarkovScattering.ParticleCubeTrace

open ParticleWalk.Walk
open scoped BigOperators

/-- XOR the independent six-bit register. The even-parity seventh bit is
automatically updated by the chart equivalence. -/
def translate (t x : Site) : Site :=
  ⟨t.val ^^^ x.val, Nat.xor_lt_two_pow t.isLt x.isLt (n := 6)⟩

@[simp] theorem translate_involutive (t x : Site) : translate t (translate t x) = x := by
  apply Fin.ext
  change t.val ^^^ (t.val ^^^ x.val) = x.val
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem translate_injective (t : Site) : Function.Injective (translate t) :=
  fun _ _ h => by simpa only [translate_involutive] using congrArg (translate t) h

private theorem pair_mask_lt : ∀ p : Pair,
    (flipMask (ports p).1 ||| flipMask (ports p).2) < 64 := by decide +kernel

theorem pairFlip_translate (t x : Site) (p : Pair) :
    pairFlip p (translate t x) = translate t (pairFlip p x) := by
  apply Fin.ext
  let m := flipMask (ports p).1 ||| flipMask (ports p).2
  have h (u : Site) : (pairFlip p u).val = u.val ^^^ m :=
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow u.isLt (pair_mask_lt p) (n := 6))
  simp only [h]
  change (t.val ^^^ x.val) ^^^ m = t.val ^^^ (pairFlip p x).val
  rw [h, Nat.xor_assoc]

theorem translate_average (t x : Site) (f : Site → ℝ) :
    (∑ y, walk.kernel (translate t x) y * f y) =
      ∑ y, walk.kernel x y * f (translate t y) := by
  rw [walk_apply, walk_apply]
  simp_rw [pairFlip_translate]

def translateWindow (t : Site) (A : Set Site) : Set Site := {x | translate t x ∈ A}

theorem translate_hitBy (t : Site) (A : Set Site) (reward : Site → ℝ) (n : ℕ) (x : Site) :
    walk.hitBy (translateWindow t A) (reward ∘ translate t) n (translate t x) =
      walk.hitBy A reward n x := by
  classical
  have h (x : Site) : translate t x ∈ translateWindow t A ↔ x ∈ A := by
    simp [translateWindow]
  induction n generalizing x with
  | zero => simp [hitBy, h]
  | succ n ih =>
    simp only [hitBy, h, Function.comp_apply, translate_involutive]
    by_cases hx : x ∈ A
    · simp [hx]
    · rw [if_neg hx, if_neg hx, translate_average]
      simp_rw [ih]

theorem translate_firstHit (t : Site) (A : Set Site) (reward : Site → ℝ) (x : Site) :
    walk.firstHit (translateWindow t A) (reward ∘ translate t) (translate t x) =
      walk.firstHit A reward x := by
  unfold firstHit
  simp_rw [translate_hitBy]

theorem translate_trace (t : Site) (A : Set Site) (x y : Site) :
    walk.trace (translateWindow t A) (translate t x) (translate t y) = walk.trace A x y := by
  classical
  have h : pointReward (translate t y) = pointReward y ∘ translate t := by
    funext z
    simp only [pointReward, Function.comp_apply]
    have he : z = translate t y ↔ translate t z = y := by
      constructor
      · rintro rfl
        exact translate_involutive t y
      · intro hz
        simpa only [translate_involutive] using congrArg (translate t) hz
    rw [he]
  unfold ParticleWalk.Walk.trace
  rw [translate_average, h]
  simp_rw [translate_firstHit]

/-- The four fixed spectators are actual SevenPortMatter internal keys. -/
def spectatorWindow (anchor : Site) : Set Site :=
  {x | SevenPortMatter.key (unpack x) = SevenPortMatter.key (unpack anchor)}

def spectatorTranslation (anchor : Site) : Site := translate anchor (electronPort 0)

def spectatorPort (anchor : Site) (i : Fin 4) : Site :=
  translate (spectatorTranslation anchor) (electronPort i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem spectatorWindow_translate : ∀ anchor : Site,
    spectatorWindow anchor = translateWindow (spectatorTranslation anchor) electronWindow := by
  have hh : ∀ a x : Site, SevenPortMatter.key (unpack x) = SevenPortMatter.key (unpack a) ↔
      SevenPortMatter.chargeSix (unpack (translate (spectatorTranslation a) x)).1 = -6 := by
    decide +kernel
  intro a
  ext x
  exact hh a x

/-- Every one-colour window with the same fixed spectators has the exact
first-return law of the electron, irrespective of those spectator values. -/
theorem spectator_first_return (anchor : Site) (i j : Fin 4) :
    walk.trace (spectatorWindow anchor) (spectatorPort anchor i) (spectatorPort anchor j) =
      if i = j then 39/63 else 8/63 := by
  unfold spectatorPort
  rw [spectatorWindow_translate, translate_trace, electron_first_return]

theorem spectator_window_ports (anchor x : Site) :
    x ∈ spectatorWindow anchor ↔ ∃ i, spectatorPort anchor i = x := by
  rw [spectatorWindow_translate]
  change translate (spectatorTranslation anchor) x ∈ electronWindow ↔ _
  rw [electron_window_ports]
  apply exists_congr
  intro i
  constructor
  · intro hi
    simpa only [spectatorPort, translate_involutive] using congrArg (translate (spectatorTranslation anchor)) hi
  · intro hi
    simpa only [spectatorPort, translate_involutive] using congrArg (translate (spectatorTranslation anchor)) hi

theorem spectator_trace_of_mem (anchor x y : Site)
    (hx : x ∈ spectatorWindow anchor) (hy : y ∈ spectatorWindow anchor) :
    walk.trace (spectatorWindow anchor) x y = if x = y then 39/63 else 8/63 := by
  obtain ⟨i, rfl⟩ := (spectator_window_ports anchor x).1 hx
  obtain ⟨j, rfl⟩ := (spectator_window_ports anchor y).1 hy
  rw [spectator_first_return]
  have h : spectatorPort anchor i = spectatorPort anchor j ↔ i = j := by
    constructor
    · exact fun h => electronPort_injective (translate_injective (spectatorTranslation anchor) h)
    · rintro rfl
      rfl
  simp only [h]

/-- Representatives of all sixteen distinct spectator keys. -/
def representative (i : Fin 16) : Site := Fin.ofNat 64 (i.val % 8 + 16 * (i.val / 8))

theorem representative_keys :
    (∀ i j : Fin 16, SevenPortMatter.key (unpack (representative i)) =
      SevenPortMatter.key (unpack (representative j)) → i = j) ∧
    (∀ k : SevenPortMatter.Key, ∃ i : Fin 16, SevenPortMatter.key (unpack (representative i)) = k) := by
  decide +kernel

end MarkovScattering.ParticleCubeTrace
