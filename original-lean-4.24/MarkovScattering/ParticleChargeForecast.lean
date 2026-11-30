import MarkovScattering.BeliefObservation
import MarkovScattering.ParticleNeutralTrace

/-! For the full uniform spinor walk, charge has seven values. Its future
prediction distinguishes eight classes. The split is forced exactly by the
two neutral states and can be read from one next-charge measurement. -/

namespace MarkovScattering.ParticleD5

noncomputable section
open Observation

def reflectionCount {O : Type*} [DecidableEq O] (tag : Spinor → O) (x : Spinor) (b : O) : ℕ :=
  ∑ r : FullRoot, if tag (fullReflect r x) = b then 1 else 0

theorem next_full {O : Type*} [DecidableEq O] (tag : Spinor → O) (x : Spinor) (b : O) :
    Observation.next uniformFullWalk.kernel tag x b = (reflectionCount tag x b : ℝ) / 20 := by
  rw [Observation.next,full_uniform_apply]
  simp [reflectionCount]

/-- Present charge and the count of one-step transitions to charge +1
(in the integer units used here +1 is written as 6). -/
def chargeForecast (x : Spinor) : ℤ × ℕ :=
  (sixElectricCharge x, reflectionCount sixElectricCharge x 6)

theorem chargeForecast_iff_classes : ∀ x y : Spinor,
    chargeForecast x = chargeForecast y ↔ photonCounts x = photonCounts y := by decide

theorem eight_forecasts : (Finset.univ.image chargeForecast).card = 8 := by decide

theorem neutral_forecasts :
    Observation.next uniformFullWalk.kernel sixElectricCharge neutralPartner 6 = 1/20 ∧
    Observation.next uniformFullWalk.kernel sixElectricCharge neutralLepton 6 = 0 := by
  rw [next_full,next_full, show reflectionCount sixElectricCharge neutralPartner 6 = 1 by decide,
    show reflectionCount sixElectricCharge neutralLepton 6 = 0 by decide]
  norm_num

theorem charge_not_lumpable : ¬ lumpable uniformFullWalk.kernel sixElectricCharge := by
  intro h
  have he := h neutralPartner neutralLepton (by decide) 6
  rw [neutral_forecasts.1,neutral_forecasts.2] at he
  norm_num at he

private theorem class_counts_complete : ∀ x y : Spinor, photonCounts x = photonCounts y →
    ∀ z : Spinor, reflectionCount photonCounts x (photonCounts z) =
      reflectionCount photonCounts y (photonCounts z) := by decide

/-- If both observers know the eight-class label, all their next-label
probabilities agree, even when their beliefs within that class differ. -/
theorem photon_classes_lumpable : lumpable uniformFullWalk.kernel photonCounts := by
  intro x y he b
  rw [next_full,next_full]
  by_cases has : ∃ z, photonCounts z = b
  · obtain ⟨z,rfl⟩ := has
    rw [class_counts_complete x y he z]
  · push_neg at has
    simp [reflectionCount, has]

def chargeFromCounts (b : ℕ × Bool × Bool) : ℤ :=
  3 - 2 * (b.1 : ℤ) - 3 * (if b.2.2 then -1 else 1)

theorem charge_from_counts : ∀ x : Spinor, chargeFromCounts (photonCounts x) = sixElectricCharge x := by decide

/-- The eight labels are exactly the equivalence classes of the present
charge together with all future charge-word probabilities of the full walk. -/
theorem classes_iff_charge_histories (x y : Spinor) :
    photonCounts x = photonCounts y ↔ sixElectricCharge x = sixElectricCharge y ∧
      ∀ w : List ℤ, likelihood uniformFullWalk.kernel sixElectricCharge w x =
        likelihood uniformFullWalk.kernel sixElectricCharge w y := by
  have hf : chargeFromCounts ∘ photonCounts = sixElectricCharge := funext charge_from_counts
  constructor
  · intro h
    refine ⟨(charge_from_counts x).symm.trans ((congrArg chargeFromCounts h).trans (charge_from_counts y)), ?_⟩
    intro w
    rw [← hf]
    exact coarse_future_words _ _ _ photon_classes_lumpable w h
  · rintro ⟨h,w⟩
    apply (chargeForecast_iff_classes x y).mp
    apply Prod.ext h
    have he : Observation.next uniformFullWalk.kernel sixElectricCharge x 6 =
        Observation.next uniformFullWalk.kernel sixElectricCharge y 6 := w [6]
    rw [next_full,next_full] at he
    have hn : (reflectionCount sixElectricCharge x 6 : ℝ) = (reflectionCount sixElectricCharge y 6 : ℝ) := by
      linarith
    exact_mod_cast hn

/-- Any Markovian observer label that still determines electric charge must
distinguish all eight forecast classes. The eight-class label itself works. -/
theorem minimal_markov_charge_refinement {L : Type*} [DecidableEq L] (tag : Spinor → L)
    (chargeOf : L → ℤ) (read : ∀ x, chargeOf (tag x) = sixElectricCharge x)
    (hl : lumpable uniformFullWalk.kernel tag) {x y : Spinor} (h : tag x = tag y) :
    photonCounts x = photonCounts y := by
  apply (chargeForecast_iff_classes x y).mp
  apply Prod.ext
  · exact (read x).symm.trans ((congrArg chargeOf h).trans (read y))
  · have he := next_coarsening uniformFullWalk.kernel tag chargeOf hl h 6
    have hf : chargeOf ∘ tag = sixElectricCharge := funext read
    rw [hf,next_full,next_full] at he
    have hc : (reflectionCount sixElectricCharge x 6 : ℝ) = (reflectionCount sixElectricCharge y 6 : ℝ) := by
      linarith
    exact_mod_cast hc

/-- The chance of seeing +1 immediately after observing zero is exactly the
observer's conditional probability on the neutral partner, divided by twenty. -/
theorem neutral_belief_forecast (p : Spinor → ℝ) (hp : supported sixElectricCharge 0 p) :
    predict p uniformFullWalk.kernel sixElectricCharge 6 = p neutralPartner / 20 := by
  unfold predict
  rw [Finset.sum_eq_single neutralPartner]
  · rw [neutral_forecasts.1]; ring
  · intro z _ hn
    by_cases hz : sixElectricCharge z = 0
    · have h := (mem_neutralObserver z).mp hz
      obtain rfl := h.resolve_left hn
      rw [neutral_forecasts.2,mul_zero]
    · simp [hp z hz]
  · simp

end
end MarkovScattering.ParticleD5
