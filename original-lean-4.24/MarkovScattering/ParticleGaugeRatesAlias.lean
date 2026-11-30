import MarkovScattering.ParticleGaugeRatesInference

namespace MarkovScattering.ParticleD5.GaugeRates

open scoped BigOperators

private def alternativeNumerator : Sector → ℕ
  | .gluon => 16
  | .u | .qFar | .qNear | .e => 3
  | .xFar | .xNear | .w => 6

private theorem alternative_weight_fraction (s : Sector) :
    alternativeWeights.atSector s = (alternativeNumerator s : ℝ) / 6 := by
  cases s <;> norm_num [Weights.atSector, alternativeWeights, alternativeNumerator]

theorem alternative_total_root_rate : ∑ r : FullRoot, alternativeWeights.atSector (sector r) = 20 := by
  simp only [alternative_weight_fraction, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [show (∑ r : FullRoot, alternativeNumerator (sector r)) = 120 by decide]
  norm_num

theorem alternative_root_rates_positive (r : FullRoot) :
    0 < alternativeWeights.atSector (sector r) := by
  generalize sector r = s
  cases s <;> norm_num [Weights.atSector, alternativeWeights]

noncomputable def alternativeWalk : ParticleWalk.Walk Spinor FullRoot :=
  fullWalk (fun r => alternativeWeights.atSector (sector r))
    (fun r => (alternative_root_rates_positive r).le)
    (by rw [alternative_total_root_rate]; norm_num)

private def witnessRoot : FullRoot := (⟨(0,1), by decide⟩, true)

def witnessState : Spinor := fullReflect witnessRoot neutralPartner

private theorem unique_root_to_witness : ∀ r : FullRoot,
    fullReflect r neutralPartner = witnessState ↔ r = witnessRoot := by
  decide

private theorem witnessRoot_sector : sector witnessRoot = .u := by decide

theorem contrasting_transition :
    uniformFullWalk.kernel neutralPartner witnessState = 1 / 20 ∧
    alternativeWalk.kernel neutralPartner witnessState = 1 / 40 := by
  classical
  have entry (rate : FullRoot → ℝ) (nonneg : ∀ r, 0 ≤ rate r)
      (total : 0 < ∑ r, rate r) :
      (fullWalk rate nonneg total).kernel neutralPartner witnessState =
        rate witnessRoot / ∑ r, rate r := by
    unfold ParticleWalk.Walk.kernel
    change (∑ r, @ite ℝ (fullReflect r neutralPartner = witnessState)
      (Classical.propDecidable _) (rate r) 0) / ∑ r, rate r = _
    simp only [unique_root_to_witness, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨?_, ?_⟩
  · unfold uniformFullWalk
    rw [entry]
    have hc : ∑ _ : FullRoot, (1 : ℝ) = (Fintype.card FullRoot : ℝ) :=
      by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [hc, full_root_count]
    norm_num
  · unfold alternativeWalk
    rw [entry, alternative_total_root_rate, witnessRoot_sector]
    norm_num [alternativeWeights, Weights.atSector]

/-- Equal gauge readings for every signed-root pair do not identify the
underlying reflection kernel, even at a common total root rate of twenty. -/
theorem equal_readings_distinct_kernels :
    (∀ r : FullRoot, reading uniformWeights unitOccupations (sector r) =
      reading alternativeWeights alternativeOccupations (sector r)) ∧
    uniformFullWalk.kernel ≠ alternativeWalk.kernel := by
  refine ⟨fun r => unknown_weight_alias.1 (sector r), ?_⟩
  intro h
  have atWitness := congrFun (congrFun h neutralPartner) witnessState
  rw [contrasting_transition.1, contrasting_transition.2] at atWitness
  norm_num at atWitness

end MarkovScattering.ParticleD5.GaugeRates
