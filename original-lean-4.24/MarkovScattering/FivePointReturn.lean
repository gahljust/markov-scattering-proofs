import MarkovScattering.PlanarTrace
import MarkovScattering.FivePoint

/-! An exact five-leg benchmark. Every physical channel has unit slack. The
two disconnected end gaps have slack two by additivity. -/

namespace MarkovScattering.FivePointReturn

open WordChain

private instance : DecidableRel threeGapPath.Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

private def unitSlack (S : Finset (Fin 3)) : ℕ :=
  if S = ∅ ∨ S = Finset.univ then 0 else if S = {0, 2} then 2 else 1

def D (S : Finset (Fin 3)) : ℝ := unitSlack S

theorem positive : PositiveSlacks D 3 := by
  refine ⟨by norm_num, fun S hs hp => ?_⟩
  have h : 0 < unitSlack S := by
    unfold unitSlack
    simp only [hs.ne_empty, hp, or_self, if_false]
    split <;> decide
  unfold D
  exact_mod_cast h

theorem bounded (S : Finset (Fin 3)) (_ : S.Nonempty) (_ : S ≠ Finset.univ) : D S ≤ 3 := by
  have h : unitSlack S ≤ 3 := by unfold unitSlack; split_ifs <;> decide
  unfold D
  exact_mod_cast h

private theorem additive : AdditiveOn threeGapPath D Finset.univ := by
  have h : ∀ A B : Finset (Fin 3), Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ¬threeGapPath.Adj a b) →
      unitSlack (A ∪ B) = unitSlack A + unitSlack B := by decide +kernel
  intro A B _ sep
  unfold D
  exact_mod_cast h A B sep.1 sep.2

/-- A true first return in the visible chain, with five cubic diagrams and
three as the kernel scale: the exact mean is 1 + 3² × 5 = 46 trace steps. -/
theorem mean_return_forty_six :
    wordTraceReturn (by decide : 0 < 3) D 3 positive bounded = 46 := by
  have hU : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [wordTraceReturn_eq (by decide : 2 ≤ 3), hU, five_point_planar_scalar D (hU ▸ additive)]
  · have h (I : Finset (Fin 3)) (hi : unitSlack I = 1) : D I = 1 := by
      unfold D
      exact_mod_cast hi
    rw [h {0} (by decide), h {1} (by decide), h {2} (by decide),
        h {0,1} (by decide), h {1,2} (by decide)]
    norm_num
  · intro I hi hn
    exact (positive.2 I hn (fun he => hi.2 ((hU ▸ he).ge))).ne'

end MarkovScattering.FivePointReturn
