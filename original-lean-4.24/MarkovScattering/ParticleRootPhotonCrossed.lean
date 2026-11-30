import MarkovScattering.ParticleRootPhotonPolytope

/-! A stochastic prefix observer for arbitrary real directed photon momenta.
The magnitudes of the internal virtualities set positive edge probabilities.
The sign measured from each directed momentum is an additional spin mark. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix WordChain
open scoped BigOperators
noncomputable section

variable {n : ℕ}

abbrev RealFour := Fin 4 → ℝ

def realFour (v : RealFour) : Momentum := fun i => (v i : ℂ)

def realGap (p : RealFour) (m : ℝ) : ℝ :=
  p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m ^ 2

def realRouted (p : RealFour) (k : Fin n → RealFour) (S : Finset (Fin n)) : RealFour :=
  p + ∑ j ∈ S, k j

theorem real_source_routing (p : RealFour) (k : Fin n → RealFour) (S : Finset (Fin n)) :
    sourceMomentum (realFour p) (fun j => realFour (k j)) S = realFour (realRouted p k S) := by
  funext i
  simp [realFour,sourceMomentum,realRouted,Finset.sum_apply]

theorem real_source_virtuality (p : RealFour) (k : Fin n → RealFour) (m : ℝ) (S : Finset (Fin n)) :
    virtuality (sourceMomentum (realFour p) (fun j => realFour (k j)) S) (m : ℂ) =
      (realGap (realRouted p k S) m : ℂ) := by
  rw [real_source_routing]
  simp [realGap,virtuality,minkowskiSquare,realFour]

def foldedClock (X : Finset (Fin n) → ℝ) : ℝ := 1 + ∑ S, |X S|

theorem foldedClock_bounds (X : Finset (Fin n) → ℝ) :
    0 < foldedClock X ∧ ∀ S, |X S| ≤ foldedClock X := by
  have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Finset (Fin n))))
    (f := fun S => |X S|) (fun S _ => abs_nonneg (X S))
  constructor
  · unfold foldedClock
    linarith
  · intro S
    have hS := Finset.single_le_sum (f := fun T => |X T|) (fun T _ => abs_nonneg (X T)) (Finset.mem_univ S)
    unfold foldedClock
    linarith

/-- A common positive clock and a real sign on each virtual electron line
give the complete single-line Dirac amplitude at *every* regular real
configuration. No positive-chamber canonical-form statement is used here. -/
theorem real_dirac_marked_prefix (hn : 0 < n) (p : RealFour) (k : Fin n → RealFour)
    (m : ℝ) (e : Fin n → Momentum) (u v : Spinor)
    (hreg : ∀ S, S.Nonempty → S ≠ Finset.univ → realGap (realRouted p k S) m ≠ 0) :
    let X := fun S => realGap (realRouted p k S) m
    let C := foldedClock X
    let D := fun S => |X S|
    let P := fun S => sourceMomentum (realFour p) (fun j => realFour (k j)) S
    let K := amputatedDiagonal (fun S => freeKinetic (P S) (m : ℂ))
    let N := fun S => if X S < 0 then -freeNumerator (P S) (m : ℂ) else freeNumerator (P S) (m : ℂ)
    let V := fun j => slash (e j)
    ((∀ w t, 0 ≤ kernel D C w t) ∧ (∀ w, ∑ t, kernel D C w t = 1) ∧
      ∀ t, ∑ w, mass D C w * kernel D C w t = mass D C t) ∧
    (v ⬝ᵥ fun d => ((sourcedKinetic K (affineSource V))⁻¹ *ᵥ sourceBoundary u) (d,Finset.univ)) =
      ∑ w ∈ leaves n, (↑(mass D C w / C^(n-1)) : ℂ) * (v ⬝ᵥ leafSpinMark N V u w) := by
  dsimp only
  let X := fun S => realGap (realRouted p k S) m
  let D := fun S => |X S|
  let C := foldedClock X
  let P := fun S => sourceMomentum (realFour p) (fun j => realFour (k j)) S
  let N := fun S => if X S < 0 then -freeNumerator (P S) (m : ℂ) else freeNumerator (P S) (m : ℂ)
  let V := fun j => slash (e j)
  let G := amputatedDiagonal (fun S => freePropagator (P S) (m : ℂ))
  have hC : 0 < C := (foldedClock_bounds X).1
  have hb := prefix_markov_odds hn D C hC (fun S hs ht => abs_pos.mpr (hreg S hs ht))
    (fun S _ _ => (foldedClock_bounds X).2 S)
  refine ⟨hb.2,?_⟩
  have hvirt (S : Finset (Fin n)) : virtuality (P S) (m : ℂ) = (X S : ℂ) :=
    real_source_virtuality p k m S
  have hG : G = prefixPropagator D N := by
    funext S
    by_cases hs : S = ∅ ∨ S = Finset.univ
    · simp [G,amputatedDiagonal,prefixPropagator,hs]
    · simp only [G,amputatedDiagonal,prefixPropagator,if_neg hs,freePropagator,hvirt]
      by_cases hneg : X S < 0
      · simp [D,N,abs_of_neg hneg,hneg]
      · simp [D,N,abs_of_nonneg (le_of_not_gt hneg),hneg]
  have hr (S : Finset (Fin n)) (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
      virtuality (P S) (m : ℂ) ≠ 0 := by
    rw [hvirt]
    exact Complex.ofReal_ne_zero.mpr (hreg S (Finset.nonempty_iff_ne_empty.mpr h₀) h₁)
  rw [diracSourcedInverse_eq_orders (m : ℂ) (realFour p) (fun j => realFour (k j)) e u hr]
  change v ⬝ᵥ responseOrders G V u Finset.univ = _
  rw [hG,responseOrders_eq_marked_prefix hn D C hC.ne' N V u,dotProduct_sum]
  exact Finset.sum_congr rfl (fun _ _ => dotProduct_smul _ _ _)

end
end MarkovScattering.ParticleDiracLine
