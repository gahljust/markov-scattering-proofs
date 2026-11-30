import MarkovScattering.ParticleFullD5
import MarkovScattering.ParticleTrace
import Mathlib.Tactic.Ring

/-!
The two neutral spinor weights do not communicate in the restricted photon
walk. The first-return trace of the full walk on those two weights has
off-diagonal probability (6/25).
-/

open scoped BigOperators

namespace MarkovScattering.ParticleD5

open ParticleWalk.Walk

def neutralObserver : Set Spinor := {x | sixElectricCharge x = 0}

theorem mem_neutralObserver : ∀ x : Spinor, x ∈ neutralObserver ↔
    x = neutralPartner ∨ x = neutralLepton := by
  change ∀ x : Spinor, sixElectricCharge x = 0 ↔ x = neutralPartner ∨ x = neutralLepton
  decide

/-- Twenty times the harmonic potential for hitting the neutral lepton before
the neutral partner. Only the two Hamming distances are needed. -/
def neutralScore (x : Spinor) : ℕ :=
  match hamming x neutralPartner, hamming x neutralLepton with
  | 0, _ => 0
  | _, 0 => 20
  | 2, 4 => 9
  | 4, 2 => 11
  | _, _ => 10

noncomputable def leptonPotential (x : Spinor) : ℝ := (neutralScore x : ℝ) / 20

private theorem score_harmonic : ∀ x : Spinor, sixElectricCharge x ≠ 0 →
    (∑ r, neutralScore (fullReflect r x)) = 20 * neutralScore x := by
  decide

private theorem reach_neutralObserver (x : Spinor) :
    ∃ y ∈ neutralObserver, uniformFullWalk.Reaches x y :=
  ⟨neutralPartner, (mem_neutralObserver _).2 (Or.inl rfl),
    (full_communicates _ (fun _ => zero_lt_one) uniformFullWalk.total_pos x neutralPartner).1⟩

private theorem potential_harmonic (x : Spinor) (hx : x ∉ neutralObserver) :
    ∑ y, uniformFullWalk.kernel x y * leptonPotential y = leptonPotential x := by
  rw [full_uniform_apply]
  simp only [leptonPotential, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  have h := score_harmonic x hx
  rw [h]
  push_cast
  ring

private theorem potential_at_partner : leptonPotential neutralPartner = 0 := by
  unfold leptonPotential
  rw [show neutralScore neutralPartner = 0 by decide]
  norm_num

private theorem potential_at_lepton : leptonPotential neutralLepton = 1 := by
  unfold leptonPotential
  rw [show neutralScore neutralLepton = 20 by decide]
  norm_num

private theorem lepton_firstHit : uniformFullWalk.firstHit neutralObserver
    (pointReward neutralLepton) = leptonPotential := by
  apply uniformFullWalk.firstHit_eq_of_harmonic reach_neutralObserver
  · intro x _
    unfold pointReward
    split <;> norm_num
  · intro x hx
    unfold pointReward
    rcases (mem_neutralObserver x).1 hx with rfl | rfl
    · rw [potential_at_partner, if_neg (by decide : neutralPartner ≠ neutralLepton)]
    · rw [potential_at_lepton, if_pos rfl]
  · exact potential_harmonic

private theorem partner_firstHit : uniformFullWalk.firstHit neutralObserver
    (pointReward neutralPartner) = fun x => 1 - leptonPotential x := by
  apply uniformFullWalk.firstHit_eq_of_harmonic reach_neutralObserver
  · intro x _
    unfold pointReward
    split <;> norm_num
  · intro x hx
    unfold pointReward
    rcases (mem_neutralObserver x).1 hx with rfl | rfl
    · rw [potential_at_partner, if_pos rfl, sub_zero]
    · rw [potential_at_lepton, if_neg (by decide : neutralLepton ≠ neutralPartner), sub_self]
  · intro x hx
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, uniformFullWalk.kernel_row_sum,
      potential_harmonic x hx]

private theorem average_potential_from_partner :
    ∑ y, uniformFullWalk.kernel neutralPartner y * leptonPotential y = 6 / 25 := by
  rw [full_uniform_apply]
  simp only [leptonPotential, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [show (∑ r, neutralScore (fullReflect r neutralPartner)) = 96 by decide]
  norm_num

private theorem average_potential_from_lepton :
    ∑ y, uniformFullWalk.kernel neutralLepton y * leptonPotential y = 19 / 25 := by
  rw [full_uniform_apply]
  simp only [leptonPotential, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [show (∑ r, neutralScore (fullReflect r neutralLepton)) = 304 by decide]
  norm_num

/-- Exact neutral photon first-return kernel for the uniform full (D_5)
spinor walk. The observed pair consists of two distinct restricted classes. -/
theorem neutral_photon_trace :
    uniformFullWalk.trace neutralObserver neutralPartner neutralPartner = 19 / 25 ∧
    uniformFullWalk.trace neutralObserver neutralPartner neutralLepton = 6 / 25 ∧
    uniformFullWalk.trace neutralObserver neutralLepton neutralPartner = 6 / 25 ∧
    uniformFullWalk.trace neutralObserver neutralLepton neutralLepton = 19 / 25 := by
  unfold ParticleWalk.Walk.trace
  simp only [lepton_firstHit, partner_firstHit, mul_sub, mul_one, Finset.sum_sub_distrib,
    uniformFullWalk.kernel_row_sum, average_potential_from_partner, average_potential_from_lepton]
  norm_num

def neutralPair : Finset Spinor := {neutralPartner, neutralLepton}

def partnerEntry : neutralPair := ⟨neutralPartner, by decide⟩

def leptonEntry : neutralPair := ⟨neutralLepton, by decide⟩

theorem neutralPair_coe : (↑neutralPair : Set Spinor) = neutralObserver := by
  ext x
  rw [mem_neutralObserver]
  change x ∈ ({neutralPartner, neutralLepton} : Finset Spinor) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton]

private theorem neutralPartner_access (x : Spinor) : uniformFullWalk.Reaches x neutralPartner :=
  (full_communicates _ (fun _ => zero_lt_one) uniformFullWalk.total_pos x neutralPartner).1

noncomputable def uniformSpinorRootedChain : FiniteReturn.RootedChain Spinor :=
  uniformFullWalk.asRootedChain neutralPartner neutralPartner_access

theorem neutral_trace_eq_standard (a b : neutralPair) :
    uniformSpinorRootedChain.traceKernel neutralPair a b =
      uniformFullWalk.trace neutralObserver a b := by
  rw [← neutralPair_coe]
  exact (uniformFullWalk.trace_eq_rootedChain_trace neutralPartner
    neutralPartner_access neutralPair partnerEntry.2 a b).symm

/-- The same exact matrix in the project's generic finite-chain trace API. -/
theorem neutral_photon_standard_trace :
    uniformSpinorRootedChain.traceKernel neutralPair partnerEntry partnerEntry = 19 / 25 ∧
    uniformSpinorRootedChain.traceKernel neutralPair partnerEntry leptonEntry = 6 / 25 ∧
    uniformSpinorRootedChain.traceKernel neutralPair leptonEntry partnerEntry = 6 / 25 ∧
    uniformSpinorRootedChain.traceKernel neutralPair leptonEntry leptonEntry = 19 / 25 := by
  simp only [neutral_trace_eq_standard]
  exact neutral_photon_trace

end MarkovScattering.ParticleD5
