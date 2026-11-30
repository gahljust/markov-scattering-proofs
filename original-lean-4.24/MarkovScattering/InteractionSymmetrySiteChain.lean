import MarkovScattering.InteractionSymmetrySites

/-! The visible subtrace of a permutation-covariant chain determines the
underlying site interaction rate and the standard-channel eigenvalue. -/

namespace MarkovScattering.InteractionSymmetry

open FiniteReturn
open scoped BigOperators
noncomputable section

private theorem rot₀ : siteRotation 0 = 1 := rfl
private theorem rot₁ : siteRotation 1 = 2 := rfl
private theorem rot₂ : siteRotation 2 = 0 := rfl
private theorem refl₀ : siteReflection 0 = 0 := rfl
private theorem refl₁ : siteReflection 1 = 2 := rfl

def siteKernel (r : ℝ) (i j : Fin 3) : ℝ := if i = j then 1-2*r else r

def siteCovariant (Q : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j, Q (siteRotation i) (siteRotation j) = Q i j) ∧
  (∀ i j, Q (siteReflection i) (siteReflection j) = Q i j)

/-- Merely knowing covariance and row normalization fixes all entries from
one observable microscopic site mixing rate. -/
theorem siteKernel_classify (Q : Fin 3 → Fin 3 → ℝ)
    (hQ : siteCovariant Q) (hs : ∀ i, ∑ j, Q i j = 1) :
    Q = siteKernel (Q 0 1) := by
  obtain ⟨hr,hf⟩ := hQ
  have d₁ := hr 0 0
  have d₂ := hr 1 1
  have o₁ := hr 0 1
  have o₂ := hr 1 2
  have o₃ := hf 0 1
  have o₄ := hr 0 2
  have o₅ := hr 1 0
  simp only [rot₀,rot₁,rot₂,refl₀,refl₁] at d₁ d₂ o₁ o₂ o₃ o₄ o₅
  have h0 := hs 0
  rw [Fin.sum_univ_three] at h0
  have hthird : (⟨2, by decide⟩ : Fin 3) = (2 : Fin 3) := rfl
  funext i j
  fin_cases i <;> fin_cases j <;> simp only [hthird] <;>
    norm_num [siteKernel, Fin.ext_iff, Fin.val_ofNat] <;>
    linarith only [d₁,d₂,o₁,o₂,o₃,o₄,o₅,h0]

theorem siteKernel_stochastic_bounds (Q : Fin 3 → Fin 3 → ℝ)
    (hQ : siteCovariant Q) (hs : ∀ i, ∑ j, Q i j = 1) (hn : ∀ i j, 0 ≤ Q i j) :
    0 ≤ Q 0 1 ∧ Q 0 1 ≤ 1/2 := by
  refine ⟨hn 0 1,?_⟩
  have h := congrFun (congrFun (siteKernel_classify Q hQ hs) 0) 0
  have hp := hn 0 0
  norm_num [siteKernel] at h
  linarith

/-- Uniform stationary measure on the actual three-site chain. -/
def siteChain (r : ℝ) (hr : 0 < r) (hmax : r ≤ 1/2) : RootedChain (Fin 3) where
  P := siteKernel r
  mass := fun _ => 1/3
  root := 0
  nonneg i j := by
    unfold siteKernel
    split
    · linarith
    · exact hr.le
  rowSum i := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [siteKernel, Fin.ext_iff, Fin.val_ofNat] <;> ring
  positive _ := by norm_num
  stationary j := by
    rw [Fin.sum_univ_three]
    fin_cases j <;> norm_num [siteKernel, Fin.ext_iff, Fin.val_ofNat] <;> ring
  toRoot i := by
    by_cases h : i = 0
    · subst i
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simpa [siteKernel,h] using hr)

def pairWindow : Finset (Fin 3) := {0,1}
def firstVisible : pairWindow := ⟨0,by simp [pairWindow]⟩
def secondVisible : pairWindow := ⟨1,by simp [pairWindow]⟩

private theorem siteChain_toSecond (r : ℝ) (hr : 0 < r) (hmax : r ≤ 1/2) :
    (siteChain r hr hmax).hitting pairWindow 2 secondVisible = 1/2 := by
  let M := siteChain r hr hmax
  have h0 : M.hitting pairWindow 0 secondVisible = 0 := by
    rw [M.hitting_visible _ _ (by simp [pairWindow])]
    norm_num [secondVisible]
  have h1 : M.hitting pairWindow 1 secondVisible = 1 := by
    rw [M.hitting_visible _ _ (by simp [pairWindow])]
    simp [secondVisible]
  have h := M.hitting_hidden pairWindow 2 (by norm_num [pairWindow, Fin.ext_iff, Fin.val_ofNat]) secondVisible
  rw [Fin.sum_univ_three, h0, h1] at h
  have h' : M.hitting pairWindow 2 secondVisible =
      r + (1-2*r) * M.hitting pairWindow 2 secondVisible := by
    simpa [M, siteChain, siteKernel, Fin.ext_iff, Fin.val_ofNat] using h
  have h'' : r * (2 * M.hitting pairWindow 2 secondVisible - 1) = 0 := by nlinarith
  have hz := (mul_eq_zero.mp h'').resolve_left hr.ne'
  linarith

/-- After deleting the third site, dominated first-hit excursions renormalize
the off-diagonal visible transition by the exact factor 3/2. -/
theorem site_trace_offDiagonal (r : ℝ) (hr : 0 < r) (hmax : r ≤ 1/2) :
    (siteChain r hr hmax).traceKernel pairWindow firstVisible secondVisible = 3*r/2 := by
  let M := siteChain r hr hmax
  have h0 : M.hitting pairWindow 0 secondVisible = 0 := by
    rw [M.hitting_visible _ _ (by simp [pairWindow])]
    norm_num [secondVisible]
  have h1 : M.hitting pairWindow 1 secondVisible = 1 := by
    rw [M.hitting_visible _ _ (by simp [pairWindow])]
    simp [secondVisible]
  change M.traceKernel pairWindow firstVisible secondVisible = _
  rw [RootedChain.traceKernel, Fin.sum_univ_three, h0, h1, siteChain_toSecond r hr hmax]
  norm_num [M, siteChain, siteKernel, firstVisible, Fin.ext_iff, Fin.val_ofNat]
  ring

/-- The site operator acts as a single measurable eigenvalue on the
entire nontrivial standard doublet. -/
theorem siteKernel_doublet_eigenvalue (r : ℝ) (x : Doublet) (i : Fin 3) :
    (∑ j, siteKernel r i j * siteCoordinates x j) =
      (1-3*r) * siteCoordinates x i := by
  have h (j : Fin 3) : siteKernel r i j * siteCoordinates x j =
      (if j = i then (1-3*r) * siteCoordinates x i else 0) + r * siteCoordinates x j := by
    by_cases hj : j = i
    · subst j
      simp [siteKernel]
      ring
    · simp [siteKernel, hj, Ne.symm hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, siteCoordinates_sum, mul_zero, add_zero]
  simp

/-- Its microscopic coupling is reconstructible from a strict first-hit
window, not just from unsuppressed microscopic transitions. -/
theorem recover_siteKernel_from_trace (r : ℝ) (hr : 0 < r) (hmax : r ≤ 1/2) :
    (siteChain r hr hmax).P =
      siteKernel (2/3 * (siteChain r hr hmax).traceKernel pairWindow firstVisible secondVisible) := by
  change siteKernel r = _
  rw [site_trace_offDiagonal]
  congr 1
  ring

end
end MarkovScattering.InteractionSymmetry
