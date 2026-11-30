import MarkovScattering.ParticleTrace
import MarkovScattering.SevenPortMatter
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact electron first return on the seven-port reflection walk

A six-bit register encodes the first six signs. The seventh is fixed by even
parity. The candidate Dirichlet functions are integer scores divided by 90.
-/

namespace MarkovScattering.ParticleCubeTrace

open ParticleWalk ParticleWalk.Walk
open scoped BigOperators

abbrev Site := Fin 64
abbrev Port := Fin 7
abbrev Pair := Fin 21
abbrev Root := Pair × Bool

def ports : Pair → Port × Port :=
  ![(0,1), (0,2), (0,3), (0,4), (0,5), (0,6),
    (1,2), (1,3), (1,4), (1,5), (1,6),
    (2,3), (2,4), (2,5), (2,6),
    (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

theorem all_ordered_port_pairs :
    (∀ p : Pair, (ports p).1 < (ports p).2) ∧
    (∀ i j : Port, i < j → ∃ p : Pair, ports p = (i,j)) ∧
    Function.Injective ports := by decide +kernel

def bit (x : Site) (i : Port) : Bool :=
  if i = 6 then
    ((((List.range 6).filter (fun j => x.val.testBit j)).length % 2) == 1)
  else x.val.testBit i.val

def unpack (x : Site) : SevenPortMatter.State :=
  (fun i => bit x (Fin.castLE (by decide) i), bit x 5, bit x 6)

def pack (s : SevenPortMatter.State) : Site :=
  Fin.ofNat 64 ((∑ i : Fin 5, if s.1 i then 2^i.val else 0) + if s.2.1 then 32 else 0)

private theorem unpack_matter : ∀ x : Site, SevenPortMatter.Matter (unpack x) := by decide +kernel
private theorem pack_unpack : ∀ x : Site, pack (unpack x) = x := by decide +kernel
private theorem unpack_pack : ∀ s : SevenPortMatter.State, SevenPortMatter.Matter s →
    unpack (pack s) = s := by decide +kernel

def matterEquiv : Site ≃ {s : SevenPortMatter.State // SevenPortMatter.Matter s} :=
  ⟨fun x => ⟨unpack x, unpack_matter x⟩, fun s => pack s.1,
    pack_unpack, fun s => Subtype.ext (unpack_pack s.1 s.2)⟩

def flipMask (i : Port) : ℕ := if i = 6 then 0 else 2^i.val

def pairFlip (p : Pair) (x : Site) : Site :=
  Fin.ofNat 64 (x.val ^^^ (flipMask (ports p).1 ||| flipMask (ports p).2))

/-- The false branch swaps the coordinates. The true branch swaps and
negates them. Equal coordinates make the swap hold, and opposite coordinates
make the swap-and-negate hold. -/
def reflect (r : Root) (x : Site) : Site :=
  if (bit x (ports r.1).1 == bit x (ports r.1).2) = r.2 then pairFlip r.1 x else x

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem reflect_involutive : ∀ r : Root, Function.Involutive (reflect r) := by
  change ∀ (r : Root) (x : Site), reflect r (reflect r x) = x
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- Coordinate check on the genuine sign vector: every other port is fixed
and each selected port receives the other's sign, negated for the plus root. -/
theorem reflect_coordinates : ∀ (r : Root) (x : Site) (k : Port),
    bit (reflect r x) k =
      if k = (ports r.1).1 then xor (bit x (ports r.1).2) r.2
      else if k = (ports r.1).2 then xor (bit x (ports r.1).1) r.2
      else bit x k := by decide +kernel

noncomputable def walk : Walk Site Root where
  reflection r := ⟨reflect r, reflect r, reflect_involutive r, reflect_involutive r⟩
  involutive := reflect_involutive
  rate _ := 1
  nonneg _ := zero_le_one
  total_pos := by norm_num [Fintype.card_prod]

private theorem reflect_pair_sum (f : Site → ℝ) (p : Pair) (x : Site) :
    f (reflect (p, true) x) + f (reflect (p, false) x) = f x + f (pairFlip p x) := by
  unfold reflect
  cases (bit x (ports p).1 == bit x (ports p).2) <;> simp [add_comm]

/-- The actual 42 equally weighted D7 roots give half a hold and one
two-bit flip of weight 1/42 for every unordered pair. -/
theorem walk_apply (x : Site) (f : Site → ℝ) :
    ∑ y, walk.kernel x y * f y = (21 * f x + ∑ p, f (pairFlip p x)) / 42 := by
  rw [walk.kernel_apply_eq_reflection_sum]
  change (∑ r : Root, 1 * f (reflect r x)) / (∑ _ : Root, (1 : ℝ)) = _
  simp only [one_mul, Fintype.sum_prod_type, Fintype.sum_bool, reflect_pair_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num

def electronPort : Fin 4 → Site := ![7, 15, 39, 47]

def electronWindow : Set Site := {x | SevenPortMatter.chargeSix (unpack x).1 = -6}

theorem electron_window_ports : ∀ x : Site, x ∈ electronWindow ↔ ∃ i, electronPort i = x := by
  change ∀ x : Site, SevenPortMatter.chargeSix (unpack x).1 = -6 ↔ ∃ i, electronPort i = x
  decide +kernel

theorem electronPort_injective : Function.Injective electronPort := by decide +kernel

def hand (x : Site) : Bool := SevenPortMatter.hand (unpack x)

def fixedDistance (x y : Site) : ℕ :=
  ([0,1,2,4] : List Port).countP (fun i => bit x i != bit y i)

def freeDistance (x y : Site) : ℕ :=
  ([3,5,6] : List Port).countP (fun i => bit x i != bit y i)

def score (x y : Site) : ℕ :=
  match fixedDistance x y, freeDistance x y with
  | 0, 0 => 90
  | 1, 1 => 24
  | 1, 3 => 18
  | 2, 0 => 27
  | 2, 2 => 21
  | 3, 1 => 23
  | 3, 3 => 21
  | 4, 0 => 24
  | 4, 2 => 22
  | _, _ => 0

noncomputable def potential (x y : Site) : ℝ := (score x y : ℝ) / 90

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem harmonic_score : ∀ (i : Fin 4) (x : Site),
    SevenPortMatter.chargeSix (unpack x).1 ≠ -6 →
    (∑ p : Pair, score (pairFlip p x) (electronPort i)) = 21 * score x (electronPort i) := by
  decide +kernel

private theorem boundary_score : ∀ i j : Fin 4,
    score (electronPort i) (electronPort j) = if i = j then 90 else 0 := by decide +kernel

private theorem window_scores : ∀ i j : Fin 4,
    21 * score (electronPort i) (electronPort j) +
      (∑ p : Pair, score (pairFlip p (electronPort i)) (electronPort j)) =
    if i = j then 2340 else 480 := by decide +kernel

def distance (x : Site) : ℕ :=
  ((List.range 6).filter (fun i => x.val.testBit i != (7 : ℕ).testBit i)).length

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem move_closer : ∀ x : Site, x ≠ electronPort 0 →
    ∃ r : Root, distance (reflect r x) < distance x := by decide +kernel

private theorem reachable_electron (x : Site) : walk.Reaches x (electronPort 0) := by
  induction x using (measure distance).wf.induction with
  | h x ih =>
    by_cases h : x = electronPort 0
    · subst x
      exact walk.reaches_self _
    · obtain ⟨r, hr⟩ := move_closer x h
      have hstep : 0 < walk.kernel x (reflect r x) := by
        rw [walk.kernel_pos_iff]
        exact ⟨r, zero_lt_one, rfl⟩
      exact walk.reaches_trans (walk.reaches_append (walk.reaches_self _) hstep)
        (ih (reflect r x) hr)

private theorem firstHit_electron (j : Fin 4) :
    walk.firstHit electronWindow (pointReward (electronPort j)) =
      fun x => potential x (electronPort j) := by
  apply walk.firstHit_eq_of_harmonic
  · intro x
    exact ⟨electronPort 0, (electron_window_ports _).2 ⟨0, rfl⟩, reachable_electron x⟩
  · intro x _
    classical
    unfold pointReward
    split <;> norm_num
  · intro x hx
    obtain ⟨i, rfl⟩ := (electron_window_ports x).1 hx
    classical
    by_cases hij : i = j
    · subst i
      rw [potential, boundary_score, if_pos rfl, pointReward, if_pos rfl]
      norm_num
    · have hne : electronPort i ≠ electronPort j := fun h => hij (electronPort_injective h)
      rw [potential, boundary_score, if_neg hij, pointReward, if_neg hne]
      norm_num
  · intro x hx
    rw [walk_apply]
    have hc := harmonic_score j x hx
    simp only [potential, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    rw [hc]
    push_cast
    ring

theorem electron_first_return (i j : Fin 4) :
    walk.trace electronWindow (electronPort i) (electronPort j) =
     if i = j then 39 / 63 else 8 / 63 := by
  unfold ParticleWalk.Walk.trace
  rw [firstHit_electron, walk_apply]
  have hs : (21 : ℝ) * (score (electronPort i) (electronPort j) : ℝ) +
      (∑ p : Pair, (score (pairFlip p (electronPort i)) (electronPort j) : ℝ)) =
      ((if i = j then 2340 else 480 : ℕ) : ℝ) := by exact_mod_cast window_scores i j
  simp only [potential, div_eq_mul_inv, ← Finset.sum_mul]
  rw [show (21 : ℝ) * ((score (electronPort i) (electronPort j) : ℝ) * (90 : ℝ)⁻¹) +
      (∑ p : Pair, (score (pairFlip p (electronPort i)) (electronPort j) : ℝ)) * (90 : ℝ)⁻¹ =
      ((21 : ℝ) * (score (electronPort i) (electronPort j) : ℝ) +
        (∑ p : Pair, (score (pairFlip p (electronPort i)) (electronPort j) : ℝ))) * (90 : ℝ)⁻¹ by ring]
  rw [hs]
  split <;> norm_num

def electronSet : Finset Site :=
  Finset.univ.filter fun x => SevenPortMatter.chargeSix (unpack x).1 = -6

theorem electronSet_coe : (↑electronSet : Set Site) = electronWindow := by
  ext x
  simp [electronSet, electronWindow]

def electronEntry (i : Fin 4) : electronSet := ⟨electronPort i, by
  change electronPort i ∈ (↑electronSet : Set Site)
  exact electronSet_coe ▸ (electron_window_ports _).2 ⟨i, rfl⟩⟩

noncomputable def rootedWalk : FiniteReturn.RootedChain Site :=
  walk.asRootedChain (electronPort 0) reachable_electron

/-- The same exact first-return entries in the project's generic finite-chain API. -/
theorem electron_standard_trace (i j : Fin 4) :
    rootedWalk.traceKernel electronSet (electronEntry i) (electronEntry j) =
      if i = j then 39/63 else 8/63 := by
  have h := walk.trace_eq_rootedChain_trace (electronPort 0)
    reachable_electron electronSet (electronEntry 0).2 (electronEntry i) (electronEntry j)
  change walk.trace (↑electronSet : Set Site) (electronPort i) (electronPort j) = _ at h
  rw [electronSet_coe] at h
  change _ = rootedWalk.traceKernel electronSet (electronEntry i) (electronEntry j) at h
  rw [← h, electron_first_return]

/-- The velocity bit is the first frame (boost) port, separately from the
hand, which is the parity of the two frame ports. -/
def velocity (x : Site) : Bool := bit x 5

private theorem electron_flip_count (side : Bool) :
    ∀ i : Fin 4, (∑ j : Fin 4, if
      (if side then velocity else hand) (electronPort i) ≠
        (if side then velocity else hand) (electronPort j) then (1 : ℕ) else 0) = 2 := by
  cases side <;> decide +kernel

theorem electron_flip (side : Bool) (i : Fin 4) :
    (∑ j : Fin 4, if
      (if side then velocity else hand) (electronPort i) ≠
        (if side then velocity else hand) (electronPort j)
      then walk.trace electronWindow (electronPort i) (electronPort j) else 0) = 16/63 := by
  let b := if side then velocity else hand
  change (∑ j : Fin 4, if b (electronPort i) ≠ b (electronPort j) then _ else 0) = _
  have hcount : (∑ j : Fin 4, if b (electronPort i) ≠ b (electronPort j) then (1 : ℝ) else 0) = 2 := by
    exact_mod_cast electron_flip_count side i
  calc
    _ = ∑ j : Fin 4, (8/63 : ℝ) * (if b (electronPort i) ≠ b (electronPort j) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : b (electronPort i) ≠ b (electronPort j)
      · have hij : i ≠ j := fun e => h (congrArg (b ∘ electronPort) e)
        simp [h, electron_first_return, hij]
      · simp [h]
    _ = _ := by rw [← Finset.mul_sum, hcount]; norm_num

theorem electron_velocity_flip (i : Fin 4) :
    (∑ j : Fin 4, if velocity (electronPort i) ≠ velocity (electronPort j)
      then walk.trace electronWindow (electronPort i) (electronPort j) else 0) = 16/63 :=
  electron_flip true i

theorem electron_hand_flip (i : Fin 4) :
    (∑ j : Fin 4, if hand (electronPort i) ≠ hand (electronPort j)
      then walk.trace electronWindow (electronPort i) (electronPort j) else 0) = 16/63 :=
  electron_flip false i

end MarkovScattering.ParticleCubeTrace
