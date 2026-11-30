import MarkovScattering.ChargedSpectrumWalk

/-! Which allowed-interaction patterns can a positive observer see when
each leg independently samples the same distribution conditional on a
shared hidden setting? This concerns positive label coincidences. -/
namespace MarkovScattering.InteractionSymmetry.Support
noncomputable section
variable {H I A : Type*} [Fintype H] [Fintype I] [Fintype A]

/-- One common setting and conditionally independent identical detectors. -/
def reading (ν : H → ℝ) (w : H → A → ℝ) (x : I → A) : ℝ := ∑ h, ν h * ∏ j, w h (x j)

theorem reading_total [DecidableEq I] (ν : H → ℝ) (w : H → A → ℝ) (norm : ∑ h, ν h = 1)
    (row : ∀ h, ∑ a, w h a = 1) : (∑ x : I → A, reading ν w x) = 1 := by
  classical
  unfold reading
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← Fintype.prod_sum,row,Finset.prod_const_one,mul_one]
  exact norm

omit [Fintype A] in
theorem reading_pos_iff (ν : H → ℝ) (w : H → A → ℝ) (prior : ∀ h, 0 ≤ ν h)
    (row : ∀ h a, 0 ≤ w h a) (x : I → A) :
    0 < reading ν w x ↔ ∃ h, 0 < ν h ∧ ∀ j, 0 < w h (x j) := by
  classical
  have nn (h : H) : 0 ≤ ∏ j, w h (x j) := Finset.prod_nonneg fun j _ => row h (x j)
  have he (h : H) : 0 < ∏ j, w h (x j) ↔ ∀ j, 0 < w h (x j) := by
    refine ⟨fun hp j => lt_of_le_of_ne (row _ _) ?_,fun hw => Finset.prod_pos fun j _ => hw j⟩
    intro hz
    have z : (∏ j, w h (x j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz.symm
    linarith
  unfold reading
  rw [Finset.sum_pos_iff_of_nonneg (fun h _ => mul_nonneg (prior h) (nn h))]
  simp only [Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hpos⟩
    rcases mul_pos_iff.mp hpos with hp | hn
    · exact ⟨h,hp.1,(he h).mp hp.2⟩
    · exact ((not_lt_of_ge (prior h)) hn.1).elim
  · rintro ⟨h,hprior,hw⟩
    exact ⟨h,mul_pos hprior ((he h).mpr hw)⟩

/-- Reusing labels means every output leg draws from labels already present
in the reference tuple, with repetitions and arbitrary order. -/
def Reuses (x y : I → A) := ∀ j, ∃ k, x k = y j

/-- An allowed tuple brings its whole Cartesian power of labels with it. -/
def Closed (R : (I → A) → Prop) := ∀ x, R x → ∀ y, Reuses x y → R y

omit [Fintype A] in
theorem reading_closed (ν : H → ℝ) (w : H → A → ℝ) (prior : ∀ h, 0 ≤ ν h)
    (row : ∀ h a, 0 ≤ w h a) : Closed (fun x : I → A => 0 < reading ν w x) := by
  intro x hx y hy
  obtain ⟨h,hν,hw⟩ := (reading_pos_iff ν w prior row x).mp hx
  refine (reading_pos_iff ν w prior row y).mpr ⟨h,hν,fun j => ?_⟩
  obtain ⟨k,hk⟩ := hy j
  exact hk ▸ hw k

private def uniformOn {X : Type*} [DecidableEq X] (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then (S.card : ℝ)⁻¹ else 0

private theorem uniform_nonneg {X : Type*} [DecidableEq X] (S : Finset X) (x : X) :
    0 ≤ uniformOn S x := by unfold uniformOn; split <;> positivity

private theorem uniform_pos {X : Type*} [DecidableEq X] (S : Finset X) (x : X) :
    0 < uniformOn S x ↔ x ∈ S := by
  by_cases hx : x ∈ S
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    simp [uniformOn,hx,hc]
  · simp [uniformOn,hx]

private theorem uniform_total {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (hS : S.Nonempty) :
    ∑ x, uniformOn S x = 1 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  simp [uniformOn,hc]

/-- Necessary and sufficient support test, with an explicit finite model
in the reverse direction. The hidden alphabet of all candidate tuples
suffices. Priors and conditional rows are normalized probabilities. -/
theorem realizable_iff_closed [DecidableEq I] [Nonempty I] (R : (I → A) → Prop) (nonempty : ∃ x, R x) :
    (∃ (ν : (I → A) → ℝ) (w : (I → A) → A → ℝ),
      ν ∈ stdSimplex ℝ (I → A) ∧ (∀ h, w h ∈ stdSimplex ℝ A) ∧
        ∀ x, (0 < reading ν w x ↔ R x)) ↔ Closed R := by
  classical
  constructor
  · rintro ⟨ν,w,prior,row,he⟩ x hx y hy
    exact (he y).mp (reading_closed ν w prior.1 (fun h => (row h).1) x ((he x).mpr hx) y hy)
  · intro closed
    let S := Finset.univ.filter R
    let labels (h : I → A) := Finset.univ.image h
    have hn : S.Nonempty := by obtain ⟨x,hx⟩ := nonempty; exact ⟨x,by simpa [S] using hx⟩
    refine ⟨uniformOn S,fun h => uniformOn (labels h),⟨uniform_nonneg _,uniform_total S hn⟩,
      fun h => ⟨uniform_nonneg _,uniform_total _ (Finset.univ_nonempty.image h)⟩,?_⟩
    intro x
    rw [reading_pos_iff _ _ (uniform_nonneg _) (fun h => uniform_nonneg _)]
    simp only [uniform_pos,S,Finset.mem_filter,Finset.mem_univ,true_and,labels,
      Finset.mem_image]
    exact ⟨fun ⟨h,hh,all⟩ => closed h hh x all,fun hx => ⟨x,hx,fun j => ⟨j,rfl⟩⟩⟩

/-- Even binary parity allows 011 but forbids 111. Positive shared
label sampling cannot implement this particular charge-conservation rule. -/
theorem binary_parity_not_closed :
    ¬ Closed (fun x : Fin 3 → Bool => (x 0 ^^ x 1 ^^ x 2) = false) := by
  intro h
  let sample : Fin 3 → Bool := ![false,true,true]
  let target : Fin 3 → Bool := fun _ => true
  have good : (sample 0 ^^ sample 1 ^^ sample 2) = false := by decide
  have reuse : Reuses sample target := fun _ => ⟨1,rfl⟩
  exact (by decide : (true ^^ true ^^ true) ≠ false) (h sample good target reuse)

/-- The same uniform binary hidden setting with a phase-sensitive detector
gives unit response to even parity and zero response to odd parity. -/
theorem signed_binary_reading (a b c : Bool) :
    let sign := fun (charge setting : Bool) => if charge && setting then (-1:ℝ) else 1
    ((∑ h : Bool, sign a h * sign b h * sign c h) / 2) =
      if (a ^^ b ^^ c) = false then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> norm_num [Fintype.sum_bool]

/-- If each leg is permitted its own deterministic detector of the same
hidden tuple, an arbitrary joint supplied law is reproduced verbatim. -/
theorem role_dependent_exact [DecidableEq I] [DecidableEq A] (ν : (I → A) → ℝ) (x : I → A) :
    (∑ h, ν h * ∏ j, (if x j=h j then (1:ℝ) else 0)) = ν x := by
  classical
  have each (h : I → A) : (∏ j, (if x j=h j then (1:ℝ) else 0)) = if x=h then 1 else 0 := by
    by_cases eq : x=h
    · simp [eq]
    · have differs : ∃ j, x j ≠ h j := by
        by_contra! same
        exact eq (funext same)
      obtain ⟨j,hj⟩ := differs
      rw [if_neg eq]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp [each,mul_ite]

end
end MarkovScattering.InteractionSymmetry.Support
