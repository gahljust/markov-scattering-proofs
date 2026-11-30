import MarkovScattering.ChargedSpectrumPoleTest
import MarkovScattering.ChargedSpectrumNeutralProbe

/-! In a nonuniform two-site reversible walk, even four identical external
mass eigenstates can have two distinct exchange masses in the same channel. -/
namespace MarkovScattering.ChargedSpectrum.TwoModeScattering
noncomputable section
open Matrix Sites WordPlanarTrees

def walk : Matrix (Fin 2) (Fin 2) ℂ := !![1/5,4/5;1/5,4/5]
def weight : Fin 2 → ℝ := ![1/5,4/5]

theorem walk_probabilities : (∀ x y, 0 < (walk x y).re) ∧ (∀ x, ∑ y, walk x y = 1) ∧
    (∀ x y, (weight x : ℂ) * walk x y = (weight y : ℂ) * walk y x) := by
  refine ⟨?_,?_,?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [walk]
  · intro x; fin_cases x <;> norm_num [walk,Fin.sum_univ_two]
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [weight,walk]

def frame : Frame walk where
  synth := !![1,2;1,-(1/2)]
  analyze := !![1/5,4/5;2/5,-(2/5)]
  gain := ![1,0]
  synth_analyze := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  analyze_synth := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  kernel_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [walk,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.diagonal_apply,Matrix.vecMul,dotProduct]

def wave : Fin 2 → ℂ := frame.synth.col 1

theorem pure_external_mode : walk *ᵥ wave = 0 ∧ frame.mass 1 1 1 = 2 ∧
    (wave * wave) = (1 : Fin 2 → ℂ) + (3/2:ℂ) • wave := by
  refine ⟨?_,?_,?_⟩
  · funext x; fin_cases x <;> norm_num [wave,frame,walk,mulVec,dotProduct,Fin.sum_univ_two,Matrix.col]
  · norm_num [Frame.mass,frame]
  · funext x; fin_cases x <;> norm_num [wave,frame,Matrix.col]

def exchange (s : ℝ) : ℂ := (frame.analyze *ᵥ (wave * (frame.green 1 1 s *ᵥ (wave*wave)))) 1

theorem exchange_formula (s : ℝ) : exchange s =
    ((1/(s-1)+(9/4)/(s-2) : ℝ) : ℂ) := by
  norm_num [exchange,wave,frame,Frame.green,Frame.denominator,Frame.mass,mulVec,dotProduct,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,Matrix.col,Matrix.vecMul]
  ring

/-- The two terms belong to the same channel. The independent crossed
channel contributes another copy at its own virtuality. -/
theorem four_identical_modes (X : Finset (Fin 2) → ℝ) :
    SpeciesTree.observe (frame.speciesData 1 1 X (fun _ => wave)) Finset.univ 0 1 =
      exchange (X {0}) + exchange (X {1}) := by
  rw [SpeciesTree.observe_eq_treeSum,SpeciesTree.treeSum,trees_two,
    Finset.sum_pair (by decide : leftTree ≠ rightTree)]
  rw [(tree_in_site_basis frame 1 1 X _ leftTree 0).1,(tree_in_site_basis frame 1 1 X _ rightTree 0).1]
  change (frame.analyze *ᵥ ((frame.green 1 1 (X {0}) *ᵥ (wave*wave))*wave)) 1 +
    exchange (X {1}) = _
  rw [mul_comm (_ *ᵥ _) wave]
  rfl

theorem no_single_exchange : ¬ ∃ b c ν : ℝ, ∀ s : ℝ, s ∉ ({1,2} : Finset ℝ) → s ≠ ν →
    exchange s = ((b+c/(s-ν) : ℝ) : ℂ) := by
  rintro ⟨b,c,ν,h⟩
  let residue (x : ℝ) := if x=1 then (1 : ℝ) else 9/4
  have test : ∀ s : ℝ, s ∉ ({1,2} : Finset ℝ) → s ≠ ν →
      0 + poleSum {1,2} residue s = b+c/(s-ν) := by
    intro s hs hν
    have e := Complex.ofReal_injective ((exchange_formula s).symm.trans (h s hs hν))
    simpa [poleSum,residue,Finset.sum_pair (by norm_num : (1:ℝ) ≠ 2)] using e
  have neq := ((poleSum_eq_single_iff ({1,2}:Finset ℝ) residue 0 c b ν).mp test).2
  by_cases h₁ : (1 : ℝ) = ν
  · have hh := neq 2
    rw [← h₁] at hh
    norm_num [netAt,residue] at hh
  · have hh := neq 1
    norm_num [netAt,residue,h₁] at hh

end
end MarkovScattering.ChargedSpectrum.TwoModeScattering
