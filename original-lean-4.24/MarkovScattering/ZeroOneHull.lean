import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Nat.Choose.Central

/-! A finite set of vectors with all coordinates equal to 0 or 1, whose affine span has
dimension `d`, has at most `2 ^ d` elements (Theorem D of the tree-amplitude paper, the
bound of Ziegler on 0/1 polytopes). Since `2 ^ d < catalan (d + 1)` for `d ≥ 2`, no such
set has `catalan (d + 1)` elements. The associahedron of dimension `d` has `catalan (d + 1)`
vertices (quoted from the literature, not formalized here), so for `d ≥ 2` it is not the
convex hull of 0/1 vectors. Finally, an extreme point of the set of row-stochastic matrices
has every entry equal to 0 or 1, so the vertices of the Markov polytope are 0/1 matrices. -/

namespace MarkovScattering.ZeroOneHull

open Module

section Bound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subspace of `ι → ℝ` of dimension `d` has a set of at most `d` coordinates on which
the vanishing of all those coordinates forces a vector of the subspace to vanish. -/
theorem exists_coordinates (V : Submodule ℝ (ι → ℝ)) :
    ∃ J : Finset ι, J.card ≤ finrank ℝ V ∧ ∀ v ∈ V, (∀ j ∈ J, v j = 0) → v = 0 := by
  let f : ι → Dual ℝ V := fun i => (LinearMap.proj i).comp V.subtype
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ f
  haveI : Fintype κ := Fintype.ofInjective a ha
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  · intro v hv h
    let K : Submodule ℝ (Dual ℝ V) := LinearMap.ker (LinearMap.applyₗ (⟨v, hv⟩ : V))
    have hle : Submodule.span ℝ (Set.range (f ∘ a)) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact h (a k) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [hsp] at hle
    ext i
    exact hle (Submodule.subset_span ⟨i, rfl⟩)

/-- **Theorem D (bound), Ziegler.** A finite set of 0/1 vectors has at most `2 ^ d`
elements, where `d` is the dimension of the direction space of its affine span. -/
theorem card_le_two_pow_finrank (S : Finset (ι → ℝ)) (hS : ∀ s ∈ S, ∀ i, s i = 0 ∨ s i = 1) :
    S.card ≤ 2 ^ finrank ℝ (vectorSpan ℝ (S : Set (ι → ℝ))) := by
  obtain ⟨J, hJ, hinj⟩ := exists_coordinates (vectorSpan ℝ (S : Set (ι → ℝ)))
  let g : (ι → ℝ) → (J → Bool) := fun s j => decide (s j = 1)
  have hg : Set.InjOn g (S : Set (ι → ℝ)) := by
    intro s hs t ht hst
    have key : s - t = 0 := by
      apply hinj
      · exact vsub_mem_vectorSpan ℝ hs ht
      · intro j hj
        have := congrFun hst ⟨j, hj⟩
        simp only [g, decide_eq_decide] at this
        rcases hS s hs j with h1 | h1 <;> rcases hS t ht j with h2 | h2 <;>
          simp_all
    exact sub_eq_zero.mp key
  calc S.card ≤ (Finset.univ : Finset (J → Bool)).card :=
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hg
    _ = 2 ^ J.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hJ

end Bound

/-- `catalan` satisfies `(n + 2) C(n+1) = 2 (2 n + 1) C(n)`. -/
theorem catalan_recurrence (n : ℕ) : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.succ_mul_centralBinom_succ n
  have : (n + 1) * ((n + 1 + 1) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    calc _ = (n + 1) * (n + 1).centralBinom := by rw [h1]
      _ = 2 * (2 * n + 1) * n.centralBinom := h3
      _ = _ := by rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this

/-- The Catalan inequality: `2 ^ d < catalan (d + 1)` for `d ≥ 2`. -/
theorem two_pow_lt_catalan {d : ℕ} (hd : 2 ≤ d) : 2 ^ d < catalan (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [catalan_three]
  | succ n hn ih =>
    have h := catalan_recurrence (n + 1)
    have h2 : 2 ^ (n + 1) * (n + 1 + 2) < catalan (n + 1 + 1) * (n + 1 + 2) := by
      have : 2 ^ (n + 1) * (n + 1 + 2) ≤ (2 * (2 * (n + 1) + 1)) * 2 ^ n := by
        rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := n)]
      have h4 : (2 * (2 * (n + 1) + 1)) * 2 ^ n < 2 * (2 * (n + 1) + 1) * catalan (n + 1) :=
        Nat.mul_lt_mul_of_pos_left ih (by omega)
      rw [mul_comm (catalan _), h]
      omega
    exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)

/-- **Theorem D (consequence).** For `d ≥ 2` no finite set of 0/1 vectors has an affine span
of dimension `d` and exactly `catalan (d + 1)` elements. The associahedron of dimension `d`
has `catalan (d + 1)` vertices (quoted from the literature), so it is not the convex hull of
0/1 vectors. -/
theorem no_zeroOne_set_with_catalan_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℝ)) (hS : ∀ s ∈ S, ∀ i, s i = 0 ∨ s i = 1)
    {d : ℕ} (hd : 2 ≤ d) (hdim : finrank ℝ (vectorSpan ℝ (S : Set (ι → ℝ))) = d) :
    S.card ≠ catalan (d + 1) := by
  intro h
  have := card_le_two_pow_finrank S hS
  rw [hdim, h] at this
  exact absurd (two_pow_lt_catalan hd) (not_lt.mpr this)

section Stochastic

variable {α β : Type*} [Fintype β] [DecidableEq β]

/-- Row-stochastic matrices: nonnegative entries, every row sums to one. -/
def rowStochastic (α β : Type*) [Fintype β] : Set (α → β → ℝ) :=
  {M | (∀ a b, 0 ≤ M a b) ∧ ∀ a, ∑ b, M a b = 1}

/-- **Vertices of the Markov polytope are 0/1.** An extreme point of the set of
row-stochastic matrices has every entry equal to 0 or 1. -/
theorem entry_zero_or_one_of_extreme {M : α → β → ℝ} (hM : M ∈ (rowStochastic α β).extremePoints ℝ)
    (a : α) (b : β) : M a b = 0 ∨ M a b = 1 := by
  classical
  obtain ⟨⟨hnn, hrow⟩, hext⟩ := hM
  by_contra hcon
  push_neg at hcon
  have hpos : 0 < M a b := lt_of_le_of_ne (hnn a b) (Ne.symm hcon.1)
  have hlt : M a b < 1 := by
    have : M a b ≤ 1 := by
      rw [← hrow a]
      exact Finset.single_le_sum (fun c _ => hnn a c) (Finset.mem_univ b)
    exact lt_of_le_of_ne this hcon.2
  -- another column with positive mass
  have hb' : ∃ b', b' ≠ b ∧ 0 < M a b' := by
    by_contra hno
    push_neg at hno
    have : ∑ c, M a c = M a b := by
      rw [Finset.sum_eq_single b]
      · intro c _ hc; exact le_antisymm (hno c hc) (hnn a c)
      · simp
    linarith [hrow a]
  obtain ⟨b', hb'b, hb'pos⟩ := hb'
  let ε := min (M a b) (M a b')
  have hε : 0 < ε := lt_min hpos hb'pos
  let D : α → β → ℝ := fun a' c => if a' = a then ((Pi.single b (1 : ℝ) : β → ℝ) c - (Pi.single b' (1 : ℝ) : β → ℝ) c) else 0
  have hDsum : ∀ a', ∑ c, D a' c = 0 := by
    intro a'
    by_cases h : a' = a <;> simp [D, h, Finset.sum_sub_distrib]
  have hmem : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (fun a' c => M a' c + σ * ε * D a' c) ∈ rowStochastic α β := by
    intro σ hσ
    refine ⟨?_, ?_⟩
    · intro a' c
      by_cases h : a' = a
      · subst h
        have h1 : ε ≤ M a' b := min_le_left _ _
        have h2 : ε ≤ M a' b' := min_le_right _ _
        have := hnn a' c
        simp only [D, if_true, Pi.single_apply]
        by_cases hcb : c = b
        · subst hcb; simp [hb'b.symm]
          rcases hσ with rfl | rfl <;> linarith
        · by_cases hcb' : c = b'
          · subst hcb'; simp [hcb]
            rcases hσ with rfl | rfl <;> linarith
          · simp [hcb, hcb']; exact this
      · simp [D, h]; exact hnn a' c
    · intro a'
      simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hDsum, mul_zero, add_zero]
      exact hrow a'
  have h1 := hmem 1 (Or.inl rfl)
  have h2 := hmem (-1) (Or.inr rfl)
  have hseg : M ∈ openSegment ℝ (fun a' c => M a' c + 1 * ε * D a' c)
      (fun a' c => M a' c + (-1) * ε * D a' c) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext a' c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have := hext h1 h2 hseg
  have hab := congrFun (congrFun this a) b
  simp only [D, if_true, Pi.single_apply, if_true, hb'b.symm] at hab
  simp at hab
  linarith

end Stochastic

end MarkovScattering.ZeroOneHull
