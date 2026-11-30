import MarkovScattering.ParticleRootMassWeak
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Neutral same-particle conjugation and a two-left mass exchange

The neutral right singlet is allowed a real Majorana insertion. The active
left entry is supplied as zero, and the Dirac term uses the existing
post-vacuum neutral mass flip. The two-left readout uses the ordinary
chirality-changing free resolvent and the supplied left weak current.
-/

namespace MarkovScattering.ParticleRootMass.Majorana

open ParticleD5 ParticleFamily.E8
open scoped BigOperators Matrix

noncomputable section

def rootId (r : RootPair) : Root := r.2.1.1

def colourCartan (r : RootPair) (i j : Fin 3) : ℤ :=
  spinGrad r.1 * (twiceWeight (rootBits r).1 (Fin.castLE (by decide) i) -
    twiceWeight (rootBits r).1 (Fin.castLE (by decide) j))

def signedBMinusL (r : RootPair) : ℤ :=
  spinGrad r.1 * threeBaryonMinusLepton (rootBits r)

/-- The same spinor chart point in the opposite branch. Family relabeling
under full E8 antipodality is kept separate from the D5 chart. -/
def conjugateChart (r : RootPair) (v : Fin 3) : RootPair :=
  atRoot (!r.1) (rootBits r) v

@[simp] private theorem atRoot_hand (b : Bool) (x : Spinor) (f : Fin 3) :
    (atRoot b x f).1 = b := rfl

private theorem sign_flip : ∀ b : Bool, spinGrad (!b) = -spinGrad b := by decide
private theorem sign_unit : ∀ b : Bool, spinGrad b = 1 ∨ spinGrad b = -1 := by decide

theorem conjugate_observations (r : RootPair) (v : Fin 3) :
    rootCharge (conjugateChart r v) = -rootCharge r ∧
    (∀ i j, colourCartan (conjugateChart r v) i j = -colourCartan r i j) ∧
    signedBMinusL (conjugateChart r v) = -signedBMinusL r := by
  simp [conjugateChart, colourCartan, rootCharge, signedBMinusL, sign_flip, neg_mul]

private theorem zero_chart : ∀ x : Spinor, sixElectricCharge x = 0 ↔
    x = neutralLepton ∨ x = neutralPartner := by decide

private theorem neutral_colours : ∀ i j : Fin 3,
    twiceWeight neutralLepton.1 (Fin.castLE (by decide) i) =
      twiceWeight neutralLepton.1 (Fin.castLE (by decide) j) ∧
    twiceWeight neutralPartner.1 (Fin.castLE (by decide) i) =
      twiceWeight neutralPartner.1 (Fin.castLE (by decide) j) := by decide

/-- For a same-particle conjugate, identical electric and diagonal colour
readings occur exactly in the two neutral lepton chart states. -/
theorem same_charge_colour_iff (r : RootPair) (v : Fin 3) :
    (rootCharge (conjugateChart r v) = rootCharge r ∧
      ∀ i j, colourCartan (conjugateChart r v) i j = colourCartan r i j) ↔
    rootBits r = neutralLepton ∨ rootBits r = neutralPartner := by
  rw [(conjugate_observations r v).1]
  constructor
  · intro h
    have hq : rootCharge r = 0 := by omega
    apply (zero_chart _).1
    rcases sign_unit r.1 with hsign | hsign <;>
      simpa [rootCharge, hsign] using hq
  · intro h
    constructor
    · have hq : sixElectricCharge (rootBits r) = 0 := (zero_chart _).2 h
      simp [rootCharge, hq]
    · intro i j
      rw [(conjugate_observations r v).2.1]
      rcases h with h | h
      · simp [colourCartan, h, (neutral_colours i j).1]
      · simp [colourCartan, h, (neutral_colours i j).2]

theorem prior_weak_singlet_only (r : RootPair) (v : Fin 3)
    (h : rootCharge (conjugateChart r v) = rootCharge r)
    (hweak : weak (rootBits r).1 ≠ 1) :
    rootBits r = neutralPartner ∧ signedBMinusL (conjugateChart r v) ≠ signedBMinusL r := by
  have hq : rootCharge r = 0 := by
    have hh := (conjugate_observations r v).1
    omega
  have hz : sixElectricCharge (rootBits r) = 0 := by
    rcases sign_unit r.1 with hsign | hsign <;> simpa [rootCharge, hsign] using hq
  rcases (zero_chart _).1 hz with hL | hR
  · exact False.elim (hweak (hL ▸ (by decide : weak neutralLepton.1 = 1)))
  · refine ⟨hR, ?_⟩
    rw [(conjugate_observations r v).2.2]
    have hc : threeBaryonMinusLepton neutralPartner = 3 := by decide
    rcases sign_unit r.1 with hs | hs <;> simp [signedBMinusL, hR, hc, hs]

/-- Negating the entire E8 root reverses these finite family indices,
including the two neutral spinor charts. -/
def conjugateFamily (i : Fin 3) : Fin 3 := (2 : Fin 3) - i

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem neutral_antipodes : ∀ (b : Bool) (f : Fin 3) (k : Fin 8),
    root (rootId (conjugateChart (atRoot b neutralPartner f) (conjugateFamily f))) k =
      -root (rootId (atRoot b neutralPartner f)) k ∧
    root (rootId (conjugateChart (atRoot b neutralLepton f) (conjugateFamily f))) k =
      -root (rootId (atRoot b neutralLepton f)) k := by
  decide +kernel

theorem unbroken_electroweak_singlet (b : Bool) (f : Fin 3) :
    t3 (atRoot b neutralPartner f) = 0 ∧ hyper (atRoot b neutralPartner f) = 0 ∧
    t3 (atRoot b neutralLepton f) ≠ 0 := by
  simp only [t3, hyper, rootBits_at, atRoot_hand]
  have hR : twiceWeak neutralPartner = 0 := by decide
  have hY : sixHypercharge neutralPartner = 0 := by decide
  have hL : twiceWeak neutralLepton = 1 := by decide
  rcases sign_unit b with hb | hb <;> norm_num [hR, hY, hL, hb]

def activeRoot (b : Bool) (f : Fin 3) : RootPair := atRoot b neutralLepton f

def sterileRoot (b : Bool) (f : Fin 3) : RootPair := rootFlip (activeRoot b f) f

def sterileConjugate (b : Bool) (f : Fin 3) : RootPair :=
  conjugateChart (sterileRoot b f) (conjugateFamily f)

theorem majorana_port_observations (b : Bool) (f : Fin 3) :
    (∀ k, root (rootId (sterileConjugate b f)) k = -root (rootId (sterileRoot b f)) k) ∧
    rootCharge (sterileRoot b f) = 0 ∧ rootCharge (sterileConjugate b f) = 0 ∧
    signedBMinusL (sterileRoot b f) ≠ signedBMinusL (sterileConjugate b f) := by
  have hs : sterileRoot b f = atRoot (!b) neutralPartner f := by
    unfold sterileRoot activeRoot rootFlip
    rw [atRoot_hand, rootBits_at, show partner neutralLepton = neutralPartner by decide]
  have hzero : sixElectricCharge neutralPartner = 0 := by decide
  have hq : rootCharge (sterileRoot b f) = 0 := by simp [hs, rootCharge, hzero]
  have hqc : rootCharge (sterileConjugate b f) = 0 := by
    rw [sterileConjugate, (conjugate_observations _ _).1, hq, neg_zero]
  refine ⟨?_, hq, hqc, ?_⟩
  · rw [sterileConjugate, hs]
    exact fun k => (neutral_antipodes (!b) f k).1
  · exact ((prior_weak_singlet_only _ _ (hqc.trans hq.symm) (by
      rw [hs, rootBits_at]
      decide)).2).symm

/-- A second ordinary Dirac flip after the Majorana event reaches the
actual conjugate active root in the corresponding conjugate family. -/
theorem majorana_path_end (b : Bool) (f : Fin 3) :
    rootFlip (sterileConjugate b f) (conjugateFamily f) =
      conjugateChart (activeRoot b f) (conjugateFamily f) := by
  have hp : partner neutralLepton = neutralPartner := by decide
  have hq : partner neutralPartner = neutralLepton := by decide
  simp [sterileConjugate, sterileRoot, activeRoot, rootFlip, conjugateChart, hp, hq,
    Bool.not_not]

/-- Local phase-marked budgets with the same unsigned destination rate for
the active–sterile Dirac pair and the sterile–antisterile Majorana pair.
The second pair carries the prescribed violation. -/
theorem positive_local_marks (b : Bool) (f : Fin 3) (d R : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      ∃ w : (RootPair × RootPair) → Fin 4 → ℝ,
        ∀ j : Bool,
          let edge := if j then (sterileRoot b f, sterileConjugate b f)
            else (activeRoot b f, sterileRoot b f)
          (∀ r, 0 < w edge r) ∧ (∑ r, w edge r) = B ∧
          (∑ r, (w edge r : ℂ) * FourPhase.phase r) = ((if j then R else d : ℝ) : ℂ) := by
  let B : ℝ := 1 + |d| + |R|
  have hs : rootBits (sterileRoot b f) = neutralPartner := by
    simp [sterileRoot, activeRoot, rootFlip, show partner neutralLepton = neutralPartner by decide]
  have ha : rootBits (activeRoot b f) ≠ neutralPartner := by
    simp [activeRoot, show neutralLepton ≠ neutralPartner by decide]
  refine ⟨B, by dsimp [B]; positivity, fun e => ?_, ?_⟩
  · exact if rootBits e.1 = neutralPartner then turnRate B R else turnRate B d
  · intro j
    cases j
    · simp only [Bool.false_eq_true, if_false, ha, unmarked_turnRate, marked_turnRate, and_true]
      intro r
      unfold turnRate
      have hcost : cost (d : ℂ) = |d| := by simp [cost_eq]
      rw [hcost]
      dsimp [B]
      linarith [FourPhase.weight_nonneg (d : ℂ) r, abs_nonneg R]
    · simp only [if_true, hs, unmarked_turnRate, marked_turnRate, and_true]
      intro r
      unfold turnRate
      have hcost : cost (R : ℂ) = |R| := by simp [cost_eq]
      rw [hcost]
      dsimp [B]
      linarith [FourPhase.weight_nonneg (R : ℂ) r, abs_nonneg d]

/-- Explicit two-channel mass block after the neutral Dirac pairing. -/
def pair (d R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, d; d, R]

def kinetic (s d R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := s • 1 - pair d R * pair d R

def polePolynomial (s d R : ℝ) : ℝ := (s - d^2)^2 - s * R^2

def activeExchange (s d R : ℝ) : ℝ := (pair d R * (kinetic s d R)⁻¹) 0 0

private theorem kinetic_entries (s d R : ℝ) :
    kinetic s d R = !![s-d^2, -(d*R); -(d*R), s-d^2-R^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kinetic, pair, Matrix.one_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.sub_apply] <;> ring

theorem pole_det (s d R : ℝ) : (kinetic s d R).det = polePolynomial s d R := by
  rw [kinetic_entries, Matrix.det_fin_two_of]
  unfold polePolynomial
  ring

theorem active_exchange_formula (s d R : ℝ) :
    activeExchange s d R = d^2 * R / polePolynomial s d R := by
  unfold activeExchange
  rw [Matrix.inv_def, pole_det, Ring.inverse_eq_inv, kinetic_entries, Matrix.adjugate_fin_two_of]
  simp [pair, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem dirac_exchange_zero (s d : ℝ) : activeExchange s d 0 = 0 := by
  rw [active_exchange_formula]
  simp

theorem detects_majorana_offshell (s d R : ℝ) (hd : d ≠ 0) (hoff : polePolynomial s d R ≠ 0) :
    activeExchange s d R = 0 ↔ R = 0 := by
  rw [active_exchange_formula, div_eq_zero_iff]
  simp [hd, hoff]

/-- The matched charged preparation reaches the active chart port. -/
theorem charged_source_to_active (b : Bool) (f : Fin 3) :
    weakEnd b (reflect 3 neutralLepton) f = atRoot b neutralLepton f ∧
    rootWeakReading b (reflect 3 neutralLepton) 1 1 f f = 1 := by
  constructor
  · unfold weakEnd
    rw [show reflect 3 (reflect 3 neutralLepton) = neutralLepton by decide]
  · rw [measured_W_frames b _ (by decide)]
    simp

/-- The two family-locked charged-current endpoint calibrations are both one.
Any dimensionful weak coupling and spin/momentum factors can be restored
outside this scalar mass-exchange reading. -/
def twoLeftReading (b : Bool) (f : Fin 3) (s d R : ℝ) : ℂ :=
  let a := rootWeakReading b (reflect 3 neutralLepton) 1 1 f f
  let c := rootWeakReading (!b) (reflect 3 neutralLepton) 1 1
    (conjugateFamily f) (conjugateFamily f)
  a * (activeExchange s d R : ℂ) * c

theorem two_left_detects (b : Bool) (f : Fin 3) (s d R : ℝ) (hd : d ≠ 0)
    (hoff : polePolynomial s d R ≠ 0) :
    twoLeftReading b f s d R = 0 ↔ R = 0 := by
  simp only [twoLeftReading, (charged_source_to_active b f).2,
    (charged_source_to_active (!b) (conjugateFamily f)).2, one_mul, mul_one,
    Complex.ofReal_eq_zero, detects_majorana_offshell s d R hd hoff]

/-- Discriminate a nonzero Majorana mass on one neutral port with the already
calibrated two-left probe. The masses in the right-hand prediction are
obtained from the marked rates on the two specified E8 edges. -/
theorem positive_marked_detector (b : Bool) (f : Fin 3) (s d R : ℝ)
    (hd : d ≠ 0) (hoff : polePolynomial s d R ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∃ w : (RootPair × RootPair) → Fin 4 → ℝ,
      let dirac := (activeRoot b f, sterileRoot b f)
      let majorana := (sterileRoot b f, sterileConjugate b f)
      let measured := fun e => (∑ r, (w e r : ℂ) * FourPhase.phase r).re
      (∀ r, 0 < w dirac r ∧ 0 < w majorana r) ∧
      (∑ r, w dirac r) = B ∧ (∑ r, w majorana r) = B ∧
      (twoLeftReading b f s (measured dirac) (measured majorana) = 0 ↔ R = 0) := by
  obtain ⟨B, hB, w, laws⟩ := positive_local_marks b f d R
  have drow := laws false
  have rrow := laws true
  simp only [Bool.false_eq_true, if_false, if_true] at drow rrow
  refine ⟨B, hB, w, fun r => ⟨drow.1 r, rrow.1 r⟩, drow.2.1, rrow.2.1, ?_⟩
  simp only [drow.2.2, rrow.2.2, Complex.ofReal_re, two_left_detects b f s d R hd hoff]

end
end MarkovScattering.ParticleRootMass.Majorana
