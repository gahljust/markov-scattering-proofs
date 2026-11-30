import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real root and probability ordering in the signed seven-port example.
The identification of the two rational functions with the actual return
probabilities is checked separately on every original state. -/

namespace MarkovScattering.SignedMassCertificate

def cubic (x : ℝ) : ℝ := x^3 + 13*x^2 - 42*x - 328
def commonFactor (x : ℝ) : ℝ := (x+3)*(x+6)*(x+9)*(x+12)
def electronFactor (x : ℝ) : ℝ := 59*x^4+1711*x^3+17094*x^2+67836*x+85800
def neutralFactor (x : ℝ) : ℝ := 5*x^4+146*x^3+1492*x^2+6266*x+8984
noncomputable def electronFlip (x : ℝ) : ℝ := 55*commonFactor x/(3*electronFactor x)
noncomputable def neutralFlip (x : ℝ) : ℝ := 11*commonFactor x/(6*neutralFactor x)

theorem root_in_interval :
    ∃ x ∈ Set.Icc (54967/10000 : ℝ) (54968/10000), cubic x = 0 := by
  apply intermediate_value_Icc (by norm_num) (f := cubic)
  · unfold cubic
    fun_prop
  · constructor <;> norm_num [cubic]

theorem flip_order {x : ℝ} (hx : 5 ≤ x) : electronFlip x < neutralFlip x := by
  have hx0 : 0 < x := by linarith
  have hD : 0 < commonFactor x := by unfold commonFactor; positivity
  have he : 0 < electronFactor x := by unfold electronFactor; positivity
  have hn : 0 < neutralFactor x := by unfold neutralFactor; positivity
  have hlast : 0 < 5176*x-4040 := by linarith
  have hdifference : electronFactor x - 10 * neutralFactor x =
      9*x^4+251*x^3+2174*x^2+(5176*x-4040) := by
    unfold electronFactor neutralFactor
    ring
  have hpositive : 0 < electronFactor x - 10 * neutralFactor x := by
    rw [hdifference]
    positivity
  unfold electronFlip neutralFlip
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_pos hD hpositive]

theorem exists_sharp_parameter_with_flip_inversion :
    ∃ x ∈ Set.Icc (54967/10000 : ℝ) (54968/10000), cubic x = 0 ∧ electronFlip x < neutralFlip x := by
  obtain ⟨x, hx, eq⟩ := root_in_interval
  exact ⟨x, hx, eq, flip_order (by linarith [hx.1])⟩

end MarkovScattering.SignedMassCertificate
