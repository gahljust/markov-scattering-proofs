import MarkovScattering.WordChain
import MarkovScattering.ParticleDiracLineResponse

/-! The positive prefix kernel supplies the scalar odds of an electron line.
The ordered matrix factors enter a separate spin reward. The same statements
apply to the positive slack chamber of the emission permutohedron, without
assuming its geometric realization for arbitrary input denominations. -/
namespace MarkovScattering.ParticleDiracLine

open scoped BigOperators Matrix
open WordChain

noncomputable section

variable {n : ℕ}

/-- Proper prefix propagator. The two exterior cells are amputated. -/
def prefixPropagator (D : Finset (Fin n) → ℝ) (N : Finset (Fin n) → SpinMatrix) :
    Finset (Fin n) → SpinMatrix :=
  amputatedDiagonal (fun S => ((D S : ℂ)⁻¹) • N S)

/-- The unweighted spin mark retains all ordered noncommuting numerators
and photon vertices, with no scalar propagator denominators. -/
def prefixSpinMark (N : Finset (Fin n) → SpinMatrix) (V : Fin n → SpinMatrix)
    (u : Spinor) (l : List (Fin n)) : Spinor :=
  responseWord (amputatedDiagonal N) V u l

private theorem response_proper_prefix (D : Finset (Fin n) → ℝ)
    (N : Finset (Fin n) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor)
    (l : List (Fin n)) (hn : l.Nodup) (hl : l.length < n) :
    responseWord (prefixPropagator D N) V u l =
      ((orderWeight D l : ℝ) : ℂ) • prefixSpinMark N V u l := by
  induction l with
  | nil => simp [responseWord, prefixSpinMark, orderWeight]
  | cons j t ih =>
    have hp : (j::t).toFinset ≠ Finset.univ := letters_ne_univ ⟨j::t,hn,hl⟩
    have he : (j::t).toFinset ≠ ∅ := by simp
    have hh := ih (List.nodup_cons.mp hn).2 (by simpa using Nat.lt_of_succ_lt hl)
    simp only [responseWord, prefixSpinMark, prefixPropagator, amputatedDiagonal, hp, he,
      or_self, if_false, orderWeight]
    simp only [prefixPropagator, prefixSpinMark] at hh
    rw [hh]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [mul_comm]

/-- For each leaf, the root-normalized stationary weight divided by the
common scale to the power `n-1` supplies all internal denominators. -/
theorem response_order_eq_leaf_odds (hn : 0 < n) (D : Finset (Fin n) → ℝ) (C : ℝ)
    (hC : C ≠ 0) (N : Finset (Fin n) → SpinMatrix) (V : Fin n → SpinMatrix)
    (u : Spinor) (l : List (Fin n)) (hl : l ∈ orders Finset.univ) :
    responseWord (prefixPropagator D N) V u l =
      (↑(mass D C (dropLast hn l hl) / C^(n-1)) : ℂ) • prefixSpinMark N V u l := by
  have hscale : mass D C (dropLast hn l hl) / C^(n-1) = orderWeight D l.tail := by
    rw [mass_scale, show (dropLast hn l hl).val.length = n-1 from dropLast_leaf hn l hl]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hC)
  rw [hscale]
  obtain ⟨hnd,hfull⟩ := (mem_orders _ _).1 hl
  cases l with
  | nil =>
    have hcard := congrArg Finset.card hfull
    simp at hcard
    omega
  | cons j t =>
    have ht := (dropLast hn (j::t) hl).property.2
    change t.length < n at ht
    have htail := response_proper_prefix D N V u t (List.nodup_cons.mp hnd).2 ht
    simp only [responseWord, prefixSpinMark, prefixPropagator, amputatedDiagonal, hfull,
      or_true, if_true, Matrix.one_mulVec, List.tail_cons]
    simp only [prefixPropagator, prefixSpinMark] at htail
    rw [htail]
    exact Matrix.mulVec_smul _ _ _

/-- Pick the unique complete reverse order corresponding to a leaf. -/
def completedLeaf (w : State n) (hw : leaf w) : List (Fin n) :=
  (exists_full_order w hw).choose

theorem completedLeaf_spec (w : State n) (hw : leaf w) :
    completedLeaf w hw ∈ orders Finset.univ ∧ (completedLeaf w hw).tail = w.val :=
  (exists_full_order w hw).choose_spec

/-- A leaf reward evaluated without any denominator factors. -/
def leafSpinMark (N : Finset (Fin n) → SpinMatrix) (V : Fin n → SpinMatrix)
    (u : Spinor) (w : State n) : Spinor :=
  if hw : leaf w then prefixSpinMark N V u (completedLeaf w hw) else 0

/-- Every full order is visited once by the stationary odds sum, and the
ordered reward restores the full spinor response. -/
theorem responseOrders_eq_marked_prefix (hn : 0 < n)
    (D : Finset (Fin n) → ℝ) (C : ℝ) (hC : C ≠ 0)
    (N : Finset (Fin n) → SpinMatrix) (V : Fin n → SpinMatrix) (u : Spinor) :
    responseOrders (prefixPropagator D N) V u Finset.univ =
      ∑ w ∈ leaves n, (↑(mass D C w / C^(n-1)) : ℂ) • leafSpinMark N V u w := by
  unfold responseOrders
  refine Finset.sum_bij (dropLast hn) (fun l hl => (mem_leaves _).2 (dropLast_leaf hn l hl)) ?_ ?_ ?_
  · intro l₁ h₁ l₂ h₂ he
    exact full_order_ext h₁ h₂ (congrArg Subtype.val he)
  · intro w hw
    obtain ⟨l, hl, hv⟩ := exists_full_order w ((mem_leaves _).1 hw)
    exact ⟨l, hl, Subtype.ext hv⟩
  · intro l hl
    have hleaf := dropLast_leaf hn l hl
    have hc := completedLeaf_spec (dropLast hn l hl) hleaf
    have he : completedLeaf (dropLast hn l hl) hleaf = l := full_order_ext hc.1 hl hc.2
    rw [leafSpinMark, dif_pos hleaf, he]
    exact response_order_eq_leaf_odds hn D C hC N V u l hl

/-- The odds in the readout come from the actual stochastic prefix kernel,
with unit root mass and a stationary mass at every state. -/
theorem prefix_markov_odds (hn : 0 < n) (D : Finset (Fin n) → ℝ) (C : ℝ)
    (hC : 0 < C) (hD : ∀ S, S.Nonempty → S ≠ Finset.univ → 0 < D S)
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) :
    mass D C (root hn) = 1 ∧
    (∀ w v, 0 ≤ kernel D C w v) ∧
    (∀ w, ∑ v, kernel D C w v = 1) ∧
    ∀ v, ∑ w, mass D C w * kernel D C w v = mass D C v :=
  ⟨mass_root D C hn, kernel_nonneg D C hC (fun S hS he => (hD S hS he).le) hu,
    kernel_sum D C, mass_stationary D C hC.ne' (fun S hS he => (hD S hS he).ne')⟩

/-- The scalar spinor contraction of the actual sourced inverse, with
positive real Dirac virtualities on every proper nonempty subset, is the
marked stationary-odds reading. The exterior spinors can be on shell:
their kinetic cells have already been amputated. -/
theorem diracSourcedInverse_eq_marked_prefix
    (hn : 0 < n) (D : Finset (Fin n) → ℝ) (C : ℝ) (hC : 0 < C)
    (hD : ∀ S, S.Nonempty → S ≠ Finset.univ → 0 < D S)
    (m : ℂ) (p : Momentum) (q e : Fin n → Momentum) (u v : Spinor)
    (hvirt : ∀ S, S.Nonempty → S ≠ Finset.univ →
      virtuality (sourceMomentum p q S) m = (D S : ℂ)) :
    let K := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p q S) m)
    let N := fun S => freeNumerator (sourceMomentum p q S) m
    let V := fun j => slash (e j)
    (v ⬝ᵥ fun d => ((sourcedKinetic K (affineSource V))⁻¹ *ᵥ sourceBoundary u) (d,Finset.univ)) =
      ∑ w ∈ leaves n, (↑(mass D C w / C^(n-1)) : ℂ) * (v ⬝ᵥ leafSpinMark N V u w) := by
  dsimp only
  let N := fun S => freeNumerator (sourceMomentum p q S) m
  let V := fun j => slash (e j)
  let G := amputatedDiagonal (fun S => freePropagator (sourceMomentum p q S) m)
  have hreg (S : Finset (Fin n)) (h₀ : S ≠ ∅) (h₁ : S ≠ Finset.univ) :
      virtuality (sourceMomentum p q S) m ≠ 0 := by
    rw [hvirt S (Finset.nonempty_iff_ne_empty.mpr h₀) h₁]
    exact Complex.ofReal_ne_zero.mpr (hD S (Finset.nonempty_iff_ne_empty.mpr h₀) h₁).ne'
  have hG : G = prefixPropagator D N := by
    funext S
    by_cases hs : S = ∅ ∨ S = Finset.univ
    · simp [G, prefixPropagator, amputatedDiagonal, hs]
    · push_neg at hs
      have he := hvirt S (Finset.nonempty_iff_ne_empty.mpr hs.1) hs.2
      simp [G, prefixPropagator, amputatedDiagonal, hs.1, hs.2, freePropagator, he, N]
  rw [diracSourcedInverse_eq_orders m p q e u hreg]
  change (v ⬝ᵥ responseOrders G V u Finset.univ) = _
  rw [hG, responseOrders_eq_marked_prefix hn D C hC.ne' N V u, dotProduct_sum]
  exact Finset.sum_congr rfl (fun _ _ => dotProduct_smul _ _ _)


end
end MarkovScattering.ParticleDiracLine
