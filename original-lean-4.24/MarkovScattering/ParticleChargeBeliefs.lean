import MarkovScattering.ParticleChargeForecast

/-! Identification of mixtures from charge-only observations in the uniform
spinor walk. One joint probability supplements the present charge histogram. -/
namespace MarkovScattering.ParticleD5
open Observation
noncomputable section

def chargeHistory (p : Spinor → ℝ) (q : ℤ) (w : List ℤ) : ℝ :=
  ∑ x, p x * (if sixElectricCharge x = q then likelihood uniformFullWalk.kernel sixElectricCharge w x else 0)

theorem chargeHistory_empty (p : Spinor → ℝ) (q : ℤ) : chargeHistory p q [] = evidence p sixElectricCharge q := by
  simp [chargeHistory,evidence,likelihood,mul_ite]

theorem neutral_plus_history (p : Spinor → ℝ) : chargeHistory p 0 [6] = p neutralPartner / 20 := by
  unfold chargeHistory
  rw [Finset.sum_eq_single neutralPartner]
  · have h : sixElectricCharge neutralPartner = 0 := by decide
    rw [if_pos h, show likelihood uniformFullWalk.kernel sixElectricCharge [6] neutralPartner = 1/20 from
      neutral_forecasts.1]
    ring
  · intro z _ hn
    by_cases hz : sixElectricCharge z = 0
    · obtain rfl := ((mem_neutralObserver z).mp hz).resolve_left hn
      rw [if_pos hz,show likelihood uniformFullWalk.kernel sixElectricCharge [6] neutralLepton = 0 from
        neutral_forecasts.2,mul_zero]
    · simp [hz]
  · simp

private theorem neutral_mass (p : Spinor → ℝ) :
    evidence p sixElectricCharge 0 = p neutralPartner + p neutralLepton := by
  rw [evidence, ← Finset.sum_filter, neutral_level]
  simp [Finset.sum_insert,show neutralLepton ≠ neutralPartner by decide,add_comm]

private theorem same_nonzero_fibre : ∀ x z : Spinor, sixElectricCharge x ≠ 0 →
    (photonCounts z = photonCounts x ↔ sixElectricCharge z = sixElectricCharge x) := by decide

private theorem neutral_singletons : ∀ z : Spinor,
    (photonCounts z = photonCounts neutralPartner ↔ z = neutralPartner) ∧
    (photonCounts z = photonCounts neutralLepton ↔ z = neutralLepton) := by decide

/-- The present charge histogram and the single joint event (0,+1) are sufficient
to recover the probability assigned to every one of the eight predictive classes. -/
theorem class_masses_from_charge (p q : Spinor → ℝ)
    (now : ∀ a, evidence p sixElectricCharge a = evidence q sixElectricCharge a)
    (one : chargeHistory p 0 [6] = chargeHistory q 0 [6]) :
    ∀ b, evidence p photonCounts b = evidence q photonCounts b := by
  intro b
  by_cases existsB : ∃ x, photonCounts x = b
  · obtain ⟨x,rfl⟩ := existsB
    by_cases hx : sixElectricCharge x = 0
    · rw [neutral_plus_history,neutral_plus_history] at one
      have hp : p neutralPartner = q neutralPartner := by linarith
      have hsum := now 0
      rw [neutral_mass,neutral_mass,hp] at hsum
      have hl := add_left_cancel hsum
      rcases (mem_neutralObserver x).mp hx with rfl | rfl
      · simpa [evidence,fun z => (neutral_singletons z).1] using hp
      · simpa [evidence,fun z => (neutral_singletons z).2] using hl
    · simpa [evidence,fun z => same_nonzero_fibre x z hx] using now (sixElectricCharge x)
  · push_neg at existsB
    simp [evidence,existsB]

private theorem sum_payoff (p : Spinor → ℝ) (f : Spinor → ℝ)
    (hk : ∀ x y, photonCounts x = photonCounts y → f x = f y) :
    let v := fun b => if h : ∃ x, photonCounts x = b then f h.choose else 0
    (∑ x, p x * f x) = ∑ b ∈ Finset.univ.image photonCounts, evidence p photonCounts b * v b := by
  dsimp only
  simp only [evidence,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have h : ∃ x, photonCounts x = photonCounts z := ⟨z,rfl⟩
  rw [Finset.sum_eq_single (photonCounts z)]
  · simp only [dif_pos h,hk _ z h.choose_spec,if_true]
  · intro b _ hne
    rw [if_neg (Ne.symm hne),zero_mul]
  · exact fun hn => (hn (Finset.mem_image_of_mem photonCounts (Finset.mem_univ z))).elim

/-- A complete observational equivalence for arbitrary initial beliefs. It
also applies to unnormalized measures by linearity. -/
theorem histories_iff_two_measurements (p q : Spinor → ℝ) :
    (∀ a w, chargeHistory p a w = chargeHistory q a w) ↔
    (∀ a, evidence p sixElectricCharge a = evidence q sixElectricCharge a) ∧
      chargeHistory p 0 [6] = chargeHistory q 0 [6] := by
  constructor
  · intro h
    exact ⟨fun a => by simpa only [chargeHistory_empty] using h a [], h 0 [6]⟩
  · rintro ⟨now,one⟩ a w
    have hm := class_masses_from_charge p q now one
    let f (x : Spinor) := if sixElectricCharge x = a then likelihood uniformFullWalk.kernel sixElectricCharge w x else 0
    have hk (x y : Spinor) (h : photonCounts x = photonCounts y) : f x = f y := by
      obtain ⟨same,words⟩ := (classes_iff_charge_histories x y).mp h
      simp only [f,same,words w]
    change (∑ x, p x * f x) = ∑ x, q x * f x
    rw [sum_payoff p f hk,sum_payoff q f hk]
    simp only [hm]

end
end MarkovScattering.ParticleD5
