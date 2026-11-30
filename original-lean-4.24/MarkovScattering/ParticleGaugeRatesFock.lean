import MarkovScattering.ParticleGaugeRates
import Mathlib.Data.Fintype.Prod

namespace MarkovScattering.ParticleD5.GaugeRates

open scoped BigOperators

abbrev SpinorPair := Spinor × Spinor

/-- Jordan–Wigner sign of the occupied ports strictly between the two
endpoints. A false bit denotes an occupied Fock port. -/
def fockSign (r : FullRoot) (x : Spinor) : ℤ :=
  let a := r.1.1.1.val
  let b := r.1.1.2.val
  let occupied := (Finset.univ.filter fun i : Fin 5 => a < i.val ∧ i.val < b ∧ x.1 i = false).card
  if occupied % 2 = 0 then 1 else -1

/-- Matrix coefficient of the directed raising or lowering operator
at its sole possible endpoint. The reflection determines that endpoint. -/
def fockCoefficient (r : FullRoot) (up : Bool) (x : Spinor) : ℤ :=
  if fullReflect r x = x ∨ x.1 r.1.1.1 ≠ up then 0 else fockSign r x

/-- A single Jordan–Wigner creation or annihilation at a port. The
coefficient is zero on forbidden occupancy and otherwise records the
parity of all earlier occupied ports. -/
def jordanWignerStep (j : Fin 5) (create : Bool) (x : Signs) : Signs × ℤ :=
  if x j = create then
    let occupied := (Finset.univ.filter fun i : Fin 5 => i < j ∧ x i = false).card
    (fun i => if i = j then !x i else x i, if occupied % 2 = 0 then 1 else -1)
  else (x, 0)

/-- Rightmost fermion operator acts first. The four cases are
creation–annihilation, two creations, and their adjoints. -/
def jordanWignerRoot (r : FullRoot) (up : Bool) (x : Signs) : Signs × ℤ :=
  let a := r.1.1.1
  let b := r.1.1.2
  let first := jordanWignerStep (if up then b else a) (up && r.2) x
  let second := jordanWignerStep (if up then a else b) (up || !r.2) first.1
  (second.1, second.2 * first.2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem fock_matches_jordan_wigner : ∀ (r : FullRoot) (up : Bool) (x : Spinor),
    (jordanWignerRoot r up x.1).2 = fockCoefficient r up x ∧
    (fockCoefficient r up x ≠ 0 → (jordanWignerRoot r up x.1).1 = (fullReflect r x).1) := by
  decide

/-- Sum of the two one-register Fock operators on an ordered pair. The
reflection is involutive, so its unique inverse gives the incoming term. -/
def fockTotal (r : FullRoot) (up : Bool) (v : SpinorPair → ℤ) (xy : SpinorPair) : ℤ :=
  let x := fullReflect r xy.1
  let y := fullReflect r xy.2
  fockCoefficient r up x * v (x, xy.2) +
    fockCoefficient r up y * v (xy.1, y)

def mirror (x : Signs) (i : Fin 5) : Bool := if i = 3 then false else !x i

def doubletSector (p : SpinorPair) : Prop := p.1.1 3 = false ∧ p.2.1 = mirror p.1.1

instance (p : SpinorPair) : Decidable (doubletSector p) :=
  inferInstanceAs (Decidable (p.1.1 3 = false ∧ p.2.1 = mirror p.1.1))

/-- Exchange sign gauge on the total-weight (e_4) sector, without the
normalization factor (1/\sqrt{8}). -/
abbrev DoubletState := {x : Spinor // x.1 3 = false}

private theorem mirror_even : ∀ x : DoubletState, EvenSigns (mirror x.1.1) := by decide

def secondHalf (x : DoubletState) : Spinor := ⟨mirror x.1.1, mirror_even x⟩

def gaugeSign (x : Spinor) : ℤ := if x.1 1 = x.1 4 then 1 else -1

def boundAmplitude (p : SpinorPair) : ℤ :=
  if doubletSector p then gaugeSign p.1 else 0

def uniformAmplitude (p : SpinorPair) : ℤ := if doubletSector p then 1 else 0

def deltaAmplitude (x : Spinor) (p : SpinorPair) : ℤ := if p = (x,x) then 1 else 0

def squaredNorm (v : SpinorPair → ℤ) : ℤ := ∑ p, (v p)^2

def pairFockNorm (v : SpinorPair → ℤ) (r : FullRoot) : ℤ :=
  squaredNorm (fockTotal r true v) + squaredNorm (fockTotal r false v)

set_option maxRecDepth 5000 in
theorem bound_norm : squaredNorm boundAmplitude = 8 := by decide

private def targets (r : FullRoot) : Finset SpinorPair :=
  (Finset.univ.image fun x : DoubletState => (fullReflect r x.1, secondHalf x)) ∪
    (Finset.univ.image fun x : DoubletState => (x.1, fullReflect r (secondHalf x)))

private theorem fock_norm_on_targets (r : FullRoot) (up : Bool) (v : SpinorPair → ℤ)
    (onlyDoublet : ∀ p, ¬ doubletSector p → v p = 0) :
    squaredNorm (fockTotal r up v) = ∑ p ∈ targets r, (fockTotal r up v p)^2 := by
  unfold squaredNorm
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ outside
  have noLeft : ¬ doubletSector (fullReflect r p.1, p.2) := by
    intro h
    let x : DoubletState := ⟨fullReflect r p.1, h.1⟩
    apply outside
    apply Finset.mem_union_left
    refine Finset.mem_image.2 ⟨x, Finset.mem_univ _, ?_⟩
    exact Prod.ext ((fullReflection r).left_inv p.1) (Subtype.ext h.2.symm)
  have noRight : ¬ doubletSector (p.1, fullReflect r p.2) := by
    intro h
    let x : DoubletState := ⟨p.1, h.1⟩
    apply outside
    apply Finset.mem_union_right
    refine Finset.mem_image.2 ⟨x, Finset.mem_univ _, ?_⟩
    have hm : secondHalf x = fullReflect r p.2 := Subtype.ext h.2.symm
    exact Prod.ext rfl (by rw [hm]; exact (fullReflection r).left_inv p.2)
  simp [fockTotal, onlyDoublet _ noLeft, onlyDoublet _ noRight]

private theorem bound_support (p : SpinorPair) (h : ¬ doubletSector p) :
    boundAmplitude p = 0 := by simp [boundAmplitude, h]

private theorem uniform_support (p : SpinorPair) (h : ¬ doubletSector p) :
    uniformAmplitude p = 0 := by simp [uniformAmplitude, h]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem bound_fock_computation : ∀ r : FullRoot,
    (∑ p ∈ targets r, (fockTotal r true boundAmplitude p)^2) +
      (∑ p ∈ targets r, (fockTotal r false boundAmplitude p)^2) =
      8 * (vectorRate r : ℤ) := by
  decide

/-- The normalized Fock response of the signed eight-state amplitude
equals the response of the minuscule vector weight. -/
theorem bound_fock_responses (r : FullRoot) :
    pairFockNorm boundAmplitude r = 8 * (vectorRate r : ℤ) := by
  unfold pairFockNorm
  rw [fock_norm_on_targets r true _ bound_support, fock_norm_on_targets r false _ bound_support]
  exact bound_fock_computation r

private theorem fock_delta_total (r : FullRoot) (up : Bool) (x : Spinor) (p : SpinorPair) :
    fockTotal r up (deltaAmplitude x) p =
      (if p = pairImage r x true then fockCoefficient r up x else 0) +
      (if p = pairImage r x false then fockCoefficient r up x else 0) := by
  let e := fullReflection r
  have left (p : SpinorPair) : (fullReflect r p.1, p.2) = (x,x) ↔ p = pairImage r x true := by
    change Equiv.prodCongr e (Equiv.refl Spinor) p = (x,x) ↔
      p = (Equiv.prodCongr e (Equiv.refl Spinor)).symm (x,x)
    exact Equiv.apply_eq_iff_eq_symm_apply _
  have right (p : SpinorPair) : (p.1, fullReflect r p.2) = (x,x) ↔ p = pairImage r x false := by
    change Equiv.prodCongr (Equiv.refl Spinor) e p = (x,x) ↔
      p = (Equiv.prodCongr (Equiv.refl Spinor) e).symm (x,x)
    exact Equiv.apply_eq_iff_eq_symm_apply _
  have ha : fockCoefficient r up (fullReflect r p.1) *
      (if (fullReflect r p.1, p.2) = (x,x) then 1 else 0) =
      (if p = pairImage r x true then fockCoefficient r up x else 0) := by
    by_cases h : (fullReflect r p.1, p.2) = (x,x)
    · have hx : fullReflect r p.1 = x := congrArg Prod.fst h
      rw [if_pos h, if_pos ((left p).1 h), mul_one, hx]
    · rw [if_neg h, if_neg (fun hp => h ((left p).2 hp)), mul_zero]
  have hb : fockCoefficient r up (fullReflect r p.2) *
      (if (p.1, fullReflect r p.2) = (x,x) then 1 else 0) =
      (if p = pairImage r x false then fockCoefficient r up x else 0) := by
    by_cases h : (p.1, fullReflect r p.2) = (x,x)
    · have hx : fullReflect r p.2 = x := congrArg Prod.snd h
      rw [if_pos h, if_pos ((right p).1 h), mul_one, hx]
    · rw [if_neg h, if_neg (fun hp => h ((right p).2 hp)), mul_zero]
  dsimp only [fockTotal, deltaAmplitude]
  rw [ha, hb]

private theorem diagonal_one_direction (r : FullRoot) (up : Bool) (x : Spinor)
    (moving : fullReflect r x ≠ x) :
    squaredNorm (fockTotal r up (deltaAmplitude x)) = 2 * fockCoefficient r up x ^ 2 := by
  unfold squaredNorm
  have expand (p : SpinorPair) : (fockTotal r up (deltaAmplitude x) p)^2 =
      (if p = pairImage r x true then fockCoefficient r up x ^ 2 else 0) +
      (if p = pairImage r x false then fockCoefficient r up x ^ 2 else 0) := by
    rw [fock_delta_total]
    by_cases h : p = pairImage r x true
    · have h' : p ≠ pairImage r x false := fun hn =>
        pair_images_distinct r x moving (h.symm.trans hn)
      simp only [if_pos h, if_neg h', add_zero]
    · by_cases h' : p = pairImage r x false
      · simp only [if_neg h, if_pos h', zero_add]
      · simp only [if_neg h, if_neg h', add_zero, zero_pow (by decide : 2 ≠ 0)]
  simp only [expand, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem fock_coefficient_unit : ∀ (r : FullRoot) (x : Spinor),
    fockCoefficient r true x ^ 2 + fockCoefficient r false x ^ 2 = (moves r x : ℤ) := by
  decide

/-- A diagonal pair has two orthogonal outgoing terms whenever a root
moves its weight, and only one of the two root orientations acts. -/
theorem diagonal_fock_response (r : FullRoot) (x : Spinor) :
    pairFockNorm (deltaAmplitude x) r = (diagonalRate r x : ℤ) := by
  by_cases h : fullReflect r x = x
  · have no (up : Bool) : fockCoefficient r up x = 0 := by simp [fockCoefficient, h]
    simp [pairFockNorm, squaredNorm, fock_delta_total, no, diagonalRate, moves, h]
  · rw [pairFockNorm, diagonal_one_direction _ _ _ h, diagonal_one_direction _ _ _ h]
    rw [← mul_add, fock_coefficient_unit]
    simp [diagonalRate]

/-- The coherent all-plus amplitude on the same eight configurations
has a nonzero gluon response. Thus the weight and reflection graph alone
do not specify the signed rate. -/
private def witnessGluon : FullRoot := (⟨(0,1), by decide⟩, false)

theorem uniform_sign_counterexample :
    sector witnessGluon = .gluon ∧ pairFockNorm boundAmplitude witnessGluon = 0 ∧
      pairFockNorm uniformAmplitude witnessGluon = 16 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [bound_fock_responses]
    decide
  · unfold pairFockNorm
    rw [fock_norm_on_targets witnessGluon true _ uniform_support,
      fock_norm_on_targets witnessGluon false _ uniform_support]
    decide

end MarkovScattering.ParticleD5.GaugeRates
