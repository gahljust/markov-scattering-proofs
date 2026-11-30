import MarkovScattering.FirstReturn

/-! Observing an already observed process. Nested first-hit traces compose, so
observers retaining different intermediate states agree on the kernel of their
common window. Their respective counts of observed steps can differ. -/

namespace MarkovScattering.FiniteReturn.RootedChain

noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (M : RootedChain Ω)

omit [DecidableEq Ω] in
private theorem minimum_nonneg (B : Finset Ω) (hr : M.root ∈ B) (f : Ω → ℝ)
    (hb : ∀ x ∈ B, 0 ≤ f x) (hh : ∀ x ∉ B, f x = ∑ y, M.P x y * f y) (x : Ω) : 0 ≤ f x := by
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ f ⟨M.root, Finset.mem_univ _⟩
  have min_at (v : Ω) := hz v (Finset.mem_univ _)
  by_contra! hx
  have hneg : f z < 0 := (min_at x).trans_lt hx
  have propagate {u v : Ω} (hu : f u = f z) (e : 0 < M.P u v) : f v = f z := by
    have hidden : u ∉ B := fun h => hneg.not_ge (hu ▸ hb u h)
    have zero : (∑ w, M.P u w * (f w - f z)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.rowSum, one_mul,
        ← hh u hidden, hu, sub_self]
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg (M.nonneg u w)
      (sub_nonneg.mpr (min_at w)))).mp zero v (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left e.ne')
  have same {v : Ω} (p : Relation.ReflTransGen (fun a b => 0 < M.P a b) z v) : f v = f z := by
    induction p with
    | refl => rfl
    | tail _ edge ih => exact propagate ih edge
  exact hneg.not_ge (same (M.toRoot z) ▸ hb M.root hr)

omit [DecidableEq Ω] in
theorem harmonic_unique (B : Finset Ω) (hr : M.root ∈ B) (f g : Ω → ℝ)
    (hb : ∀ x ∈ B, f x = g x) (hf : ∀ x ∉ B, f x = ∑ y, M.P x y * f y)
    (hg : ∀ x ∉ B, g x = ∑ y, M.P x y * g y) (x : Ω) : f x = g x := by
  have le (u v : Ω → ℝ) (h : ∀ z ∈ B, u z = v z)
      (hu : ∀ z ∉ B, u z = ∑ y, M.P z y * u y) (hv : ∀ z ∉ B, v z = ∑ y, M.P z y * v y) :
      v x ≤ u x := by
    apply sub_nonneg.mp (M.minimum_nonneg B hr (fun z => u z - v z) (fun z hz => by simp [h z hz]) _ x)
    intro z hz
    simp only [mul_sub, Finset.sum_sub_distrib, ← hu z hz, ← hv z hz]
  exact le_antisymm (le g f (fun z hz => (hb z hz).symm) hg hf) (le f g hb hf hg)

/-- Expected payoff at the first hit of a visible state. -/
def extend (B : Finset Ω) (f : B → ℝ) (x : Ω) : ℝ := ∑ b : B, M.hitting B x b * f b

theorem extend_visible (B : Finset Ω) (f : B → ℝ) (x : B) : M.extend B f x.val = f x := by
  simp only [extend, M.hitting_visible B x.val x.property, ← Subtype.ext_iff, ite_mul, one_mul, zero_mul]
  simp

theorem extend_hidden (B : Finset Ω) (f : B → ℝ) (x : Ω) (hx : x ∉ B) :
    M.extend B f x = ∑ y, M.P x y * M.extend B f y := by
  simp only [extend, M.hitting_hidden B x hx, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem next_extend (B : Finset Ω) (f : B → ℝ) (x : B) :
    (∑ y, M.P x.val y * M.extend B f y) = ∑ b, M.traceKernel B x b * f b := by
  simp only [extend, traceKernel, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The smaller observation window considered as a subset of the larger one. -/
def inside (A B : Finset Ω) : Finset B := Finset.univ.filter (fun x => x.val ∈ A)

omit [Fintype Ω] in
@[simp] theorem mem_inside (A B : Finset Ω) (x : B) : x ∈ inside A B ↔ x.val ∈ A := by
  simp [inside]

def nestedPoint {A B : Finset Ω} (h : A ⊆ B) (a : A) : inside A B :=
  ⟨⟨a.val,h a.property⟩,(mem_inside A B _).mpr a.property⟩

private theorem extend_hitting {A B : Finset Ω} (hAB : A ⊆ B) (hr : M.root ∈ A) (a : A) (x : Ω) :
    M.extend B (fun b => M.hitting A b.val a) x = M.hitting A x a := by
  apply M.harmonic_unique B (hAB hr)
  · intro z hz
    exact M.extend_visible B _ ⟨z,hz⟩
  · exact M.extend_hidden B _
  · exact fun z hz => M.hitting_hidden A z (fun h => hz (hAB h)) a

theorem nested_hitting {A B : Finset Ω} (hAB : A ⊆ B) (hr : M.root ∈ A) (a : A) (x : B) :
    (M.trace B (hAB hr)).hitting (inside A B) x (nestedPoint hAB a) = M.hitting A x.val a := by
  let T := M.trace B (hAB hr)
  have hr' : T.root ∈ inside A B := (mem_inside A B _).mpr hr
  apply T.harmonic_unique (inside A B) hr' (fun z => T.hitting (inside A B) z (nestedPoint hAB a))
    (fun z => M.hitting A z.val a) _ _ _ x
  · intro z hz
    dsimp only
    rw [T.hitting_visible _ z hz, M.hitting_visible A z.val ((mem_inside A B z).mp hz)]
    simp [nestedPoint, Subtype.ext_iff]
  · exact fun z hz => T.hitting_hidden _ z hz _
  · intro z hz
    dsimp only
    rw [M.hitting_hidden A z.val (fun h => hz ((mem_inside A B z).mpr h)) a]
    calc
      _ = ∑ y, M.P z.val y * M.extend B (fun b => M.hitting A b.val a) y := by
        simp only [M.extend_hitting hAB hr a]
      _ = _ := M.next_extend B _ z

/-- The first positive-time transition seen in two successive observations
agrees entry by entry with direct observation of the same final states. -/
theorem trace_of_trace {A B : Finset Ω} (hAB : A ⊆ B) (hr : M.root ∈ A) (a b : A) :
    (M.trace B (hAB hr)).traceKernel (inside A B) (nestedPoint hAB a) (nestedPoint hAB b) =
      M.traceKernel A a b := by
  change (∑ z : B, M.traceKernel B ⟨a.val,hAB a.property⟩ z *
    (M.trace B (hAB hr)).hitting (inside A B) z (nestedPoint hAB b)) = _
  simp_rw [M.nested_hitting hAB hr b]
  rw [← M.next_extend B (fun z => M.hitting A z.val b) ⟨a.val,hAB a.property⟩]
  simp only [M.extend_hitting hAB hr b, traceKernel]

/-- Two distinct observers can compare their common window without knowing the
states the other observer retained along the way. -/
theorem common_window_agreement {A B C : Finset Ω} (hB : A ⊆ B) (hC : A ⊆ C)
    (hr : M.root ∈ A) (a b : A) :
    (M.trace B (hB hr)).traceKernel (inside A B) (nestedPoint hB a) (nestedPoint hB b) =
    (M.trace C (hC hr)).traceKernel (inside A C) (nestedPoint hC a) (nestedPoint hC b) :=
  (M.trace_of_trace hB hr a b).trans (M.trace_of_trace hC hr a b).symm

end
end MarkovScattering.FiniteReturn.RootedChain
