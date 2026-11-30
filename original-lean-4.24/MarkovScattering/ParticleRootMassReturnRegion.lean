import MarkovScattering.ParticleRootMassReturns

namespace MarkovScattering.ParticleRootMass

open scoped BigOperators

noncomputable section

abbrev FamilyMatrix := Matrix (Fin 3) (Fin 3) ℝ

def inferredHold (T : FamilyMatrix) : ℝ := (T.trace - 1) / 2

/-- Row sums and symmetry determine all three diagonal entries from the
off-diagonal transposition rates. This representation allows a signed hold. -/
theorem symmetric_family_decomposition (T : FamilyMatrix)
    (hsym : ∀ i j, T i j = T j i) (hrow : ∀ i, ∑ j, T i j = 1) :
    T = allFamilyMatrix (inferredHold T) (T 1 2) (T 0 2) (T 0 1) := by
  have r₀ := hrow 0
  have r₁ := hrow 1
  have r₂ := hrow 2
  simp only [Fin.sum_univ_three] at r₀ r₁ r₂
  have h₀₁ := hsym 0 1
  have h₀₂ := hsym 0 2
  have h₁₂ := hsym 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [allFamilyMatrix, inferredHold, Matrix.trace, Matrix.diag, Fin.sum_univ_three] <;>
    linarith

/-- Recover the four rates from any normalized transposition representation. -/
theorem normalized_family_unique (T : FamilyMatrix) (h a b c : ℝ)
    (hn : h+a+b+c=1) (he : T = allFamilyMatrix h a b c) :
    h = inferredHold T ∧ a = T 1 2 ∧ b = T 0 2 ∧ c = T 0 1 := by
  rw [he]
  simp [inferredHold, allFamilyMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  linarith

/-- Among symmetric stochastic triples, exactly the matrices of trace at
least one are convex mixtures of the identity and the three transpositions.
The rates in the representation are unique by `normalized_family_unique`. -/
theorem family_mixture_iff_trace (T : FamilyMatrix) (hsym : ∀ i j, T i j = T j i)
    (hrow : ∀ i, ∑ j, T i j = 1) (hpos : ∀ i j, 0 ≤ T i j) :
    (∃ h a b c : ℝ, 0 ≤ h ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      h+a+b+c=1 ∧ T = allFamilyMatrix h a b c) ↔ 1 ≤ T.trace := by
  constructor
  · rintro ⟨h,a,b,c,hh,_,_,_,hn,he⟩
    have hu := (normalized_family_unique T h a b c hn he).1
    unfold inferredHold at hu
    linarith
  · intro ht
    have he := symmetric_family_decomposition T hsym hrow
    have hr := hrow 0
    rw [he] at hr
    simp [Fin.sum_univ_three, allFamilyMatrix] at hr
    exact ⟨inferredHold T, T 1 2, T 0 2, T 0 1,
      div_nonneg (sub_nonneg.mpr ht) (by norm_num),
      hpos 1 2, hpos 0 2, hpos 0 1, by linarith, he⟩

def returnCenter (r₁ : ℝ) : ℝ := (3*r₁-1)/2

def returnSpread (r₁ r₂ : ℝ) : ℝ := (3*r₂-1)/2-(returnCenter r₁)^2

/-- Exact feasible region of two anonymous return readings. It makes no
assumption about which family was visited or which transposition occurs. -/
theorem two_returns_feasible (r₁ r₂ : ℝ) :
    (∃ h a b c : ℝ, 0 ≤ h ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ h+a+b+c=1 ∧
      returnRate (allFamilyMatrix h a b c) 1 = r₁ ∧
      returnRate (allFamilyMatrix h a b c) 2 = r₂) ↔
    0 ≤ returnCenter r₁ ∧ returnCenter r₁ ≤ 1 ∧
      0 ≤ returnSpread r₁ r₂ ∧ returnSpread r₁ r₂ ≤ (1-returnCenter r₁)^2 := by
  constructor
  · rintro ⟨h,a,b,c,hh,ha,hb,hc,hn,rfl,rfl⟩
    obtain ⟨he, hd⟩ := two_returns_identify h a b c hn
    change returnCenter _ = h at he
    change returnSpread _ _ = spread a b c at hd
    rw [he,hd]
    refine ⟨hh, by linarith, spread_nonneg _ _ _, ?_⟩
    have ht : 1 - h = a+b+c := by linarith
    rw [ht]
    unfold spread
    nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]
  · rintro ⟨hh,hh',hd,hd'⟩
    let h := returnCenter r₁
    let d := returnSpread r₁ r₂
    let s := Real.sqrt d
    let a := (1-h+2*s)/3
    let b := (1-h-s)/3
    have hsq : s^2 = d := Real.sq_sqrt hd
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hsb : s ≤ 1-h := by
      have hh₁ : 0 ≤ 1-h := by dsimp [h]; linarith
      have hs' : s^2 ≤ (1-h)^2 := hsq ▸ hd'
      nlinarith
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hn : h+a+b+b=1 := by dsimp only [a,b]; ring
    have hab : spread a b b = s^2 := by unfold spread; dsimp only [a,b]; ring
    obtain ⟨he, hv⟩ := two_returns_identify h a b b hn
    change returnCenter _ = h at he
    change returnSpread _ _ = spread a b b at hv
    refine ⟨h,a,b,b,hh,ha,hb,hb,hn, ?_, ?_⟩
    · change (3 * returnRate (allFamilyMatrix h a b b) 1 - 1) / 2 = (3*r₁-1)/2 at he
      linarith
    · rw [hab,hsq] at hv
      unfold returnSpread at hv
      rw [he] at hv
      unfold d returnSpread at hv
      change (3 * returnRate (allFamilyMatrix h a b b) 2 - 1) / 2 - h^2 =
        (3*r₂-1)/2-h^2 at hv
      linarith

/-- The held-out third return adds an exact equality to the feasible
two-reading region. Thus all three anonymous returns are jointly realizable
precisely when the two feasibility bounds and this prediction hold. -/
theorem three_returns_feasible (r₁ r₂ r₃ : ℝ) :
    (∃ h a b c : ℝ, 0 ≤ h ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ h+a+b+c=1 ∧
      returnRate (allFamilyMatrix h a b c) 1 = r₁ ∧
      returnRate (allFamilyMatrix h a b c) 2 = r₂ ∧
      returnRate (allFamilyMatrix h a b c) 3 = r₃) ↔
    (0 ≤ returnCenter r₁ ∧ returnCenter r₁ ≤ 1 ∧
      0 ≤ returnSpread r₁ r₂ ∧ returnSpread r₁ r₂ ≤ (1-returnCenter r₁)^2) ∧
    2*(3*r₃-1) = (3*r₁-1)*(3*(3*r₂-1)-(3*r₁-1)^2) := by
  constructor
  · rintro ⟨h,a,b,c,hh,ha,hb,hc,hn,h₁,h₂,h₃⟩
    refine ⟨(two_returns_feasible _ _).1 ⟨h,a,b,c,hh,ha,hb,hc,hn,h₁,h₂⟩, ?_⟩
    have H := heldout_return h a b c hn
    dsimp only at H
    simpa only [h₁,h₂,h₃] using H
  · rintro ⟨hregion,hpred⟩
    obtain ⟨h,a,b,c,hh,ha,hb,hc,hn,h₁,h₂⟩ := (two_returns_feasible _ _).2 hregion
    refine ⟨h,a,b,c,hh,ha,hb,hc,hn,h₁,h₂, ?_⟩
    have H := heldout_return h a b c hn
    dsimp only at H
    rw [h₁,h₂] at H
    linarith

/-- The uniform non-holding walk on the triangle is a symmetric stochastic
kernel excluded by the root-transposition mixture constraint. -/
def triangleFamilyWalk : FamilyMatrix := fun i j => if i = j then 0 else 1/2

theorem triangle_family_rejected :
    (∀ i j, triangleFamilyWalk i j = triangleFamilyWalk j i) ∧
    (∀ i j, 0 ≤ triangleFamilyWalk i j) ∧
    (∀ i, ∑ j, triangleFamilyWalk i j = 1) ∧
    returnRate triangleFamilyWalk 1 = 0 ∧
    ¬ ∃ h a b c : ℝ, 0 ≤ h ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ h+a+b+c=1 ∧
      triangleFamilyWalk = allFamilyMatrix h a b c := by
  have hs (i j : Fin 3) : triangleFamilyWalk i j = triangleFamilyWalk j i := by
    fin_cases i <;> fin_cases j <;> rfl
  have hp (i j : Fin 3) : 0 ≤ triangleFamilyWalk i j := by
    fin_cases i <;> fin_cases j <;> norm_num [triangleFamilyWalk]
  have hr (i : Fin 3) : ∑ j, triangleFamilyWalk i j = 1 := by
    fin_cases i <;> norm_num [triangleFamilyWalk, Fin.sum_univ_three, Fin.ext_iff]
  refine ⟨hs,hp,hr, by norm_num [returnRate, triangleFamilyWalk, Matrix.trace,
    Matrix.diag, Fin.sum_univ_three], ?_⟩
  rw [family_mixture_iff_trace _ hs hr hp]
  norm_num [triangleFamilyWalk, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

end
end MarkovScattering.ParticleRootMass
