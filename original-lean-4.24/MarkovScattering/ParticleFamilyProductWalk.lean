import MarkovScattering.ParticleFamilyCertificate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Disjoint sets of reflection generators acting independently on matter and
family. The joint walk mixes the two single-coordinate kernels. -/

namespace MarkovScattering.ParticleFamily

open ParticleWalk
open scoped BigOperators

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Each step chooses a generator of one of the two factors. -/
def productWalk (U : Walk X I) (V : Walk Y J) : Walk (X × Y) (I ⊕ J) where
  reflection
    | .inl i => (U.reflection i).prodCongr (Equiv.refl Y)
    | .inr j => (Equiv.refl X).prodCongr (V.reflection j)
  involutive := by
    intro ij x
    cases ij with
    | inl i => exact Prod.ext (U.involutive i x.1) rfl
    | inr j => exact Prod.ext rfl (V.involutive j x.2)
  rate := Sum.elim U.rate V.rate
  nonneg := by intro ij; cases ij; exact U.nonneg _; exact V.nonneg _
  total_pos := by
    rw [Fintype.sum_sum_type]
    exact add_pos U.total_pos V.total_pos

private theorem reaches_append_generator (W : Walk X I) (x : X) (i : I) (hi : 0 < W.rate i) :
    W.Reaches x (W.reflection i x) :=
  W.reaches_append (W.reaches_self x) ((W.kernel_pos_iff _ _).2 ⟨i, hi, rfl⟩)

private theorem word_left_lifts (U : Walk X I) (V : Walk Y J) (x x' : X) (y : Y)
    (h : U.Reaches x x') : (productWalk U V).Reaches (x,y) (x',y) := by
  obtain ⟨word, hw, rfl⟩ := (reaches_iff_word U x x').1 h
  clear h
  induction word generalizing x with
  | nil => exact (productWalk U V).reaches_self _
  | cons i word ih =>
    apply (productWalk U V).reaches_trans
      (y := (U.reflection i x,y))
    · exact reaches_append_generator (productWalk U V) (x,y) (.inl i) (hw i (List.mem_cons_self ..))
    · exact ih _ (fun j hj => hw j (List.mem_cons_of_mem i hj))

private theorem word_right_lifts (U : Walk X I) (V : Walk Y J) (x : X) (y y' : Y)
    (h : V.Reaches y y') : (productWalk U V).Reaches (x,y) (x,y') := by
  obtain ⟨word, hw, rfl⟩ := (reaches_iff_word V y y').1 h
  clear h
  induction word generalizing y with
  | nil => exact (productWalk U V).reaches_self _
  | cons j word ih =>
    apply (productWalk U V).reaches_trans
      (y := (x,V.reflection j y))
    · exact reaches_append_generator (productWalk U V) (x,y) (.inr j) (hw j (List.mem_cons_self ..))
    · exact ih _ (fun i hi => hw i (List.mem_cons_of_mem j hi))

theorem product_reaches_iff (U : Walk X I) (V : Walk Y J) (x x' : X × Y) :
    (productWalk U V).Reaches x x' ↔ U.Reaches x.1 x'.1 ∧ V.Reaches x.2 x'.2 := by
  constructor
  · intro h
    obtain ⟨word, hw, rfl⟩ := (reaches_iff_word (productWalk U V) x x').1 h
    clear h
    induction word generalizing x with
    | nil => exact ⟨U.reaches_self _, V.reaches_self _⟩
    | cons ij word ih =>
      have H := ih ((productWalk U V).reflection ij x)
        (fun i hi => hw i (List.mem_cons_of_mem ij hi))
      have hpos := hw ij (List.mem_cons_self ..)
      cases ij with
      | inl i => exact ⟨U.reaches_trans (reaches_append_generator U x.1 i hpos) H.1, H.2⟩
      | inr j => exact ⟨H.1, V.reaches_trans (reaches_append_generator V x.2 j hpos) H.2⟩
  · rintro ⟨hx,hy⟩
    exact (productWalk U V).reaches_trans (word_left_lifts U V _ _ _ hx)
      (word_right_lifts U V _ _ _ hy)

theorem product_communicates_iff (U : Walk X I) (V : Walk Y J) (x x' : X × Y) :
    (productWalk U V).Communicates x x' ↔
      U.Communicates x.1 x'.1 ∧ V.Communicates x.2 x'.2 := by
  rw [(productWalk U V).communicates_iff_reaches, U.communicates_iff_reaches,
    V.communicates_iff_reaches]
  exact product_reaches_iff U V x x'

omit [Fintype X] [Fintype Y] in
/-- The transition probabilities are the convex combination of the
two kernels acting on separate coordinates. -/
theorem product_kernel [DecidableEq X] [DecidableEq Y] (U : Walk X I) (V : Walk Y J) (x y : X × Y) :
    (productWalk U V).kernel x y =
      ((∑ i, U.rate i) * (if x.2 = y.2 then U.kernel x.1 y.1 else 0) +
        (∑ j, V.rate j) * (if x.1 = y.1 then V.kernel x.2 y.2 else 0)) /
        ((∑ i, U.rate i) + ∑ j, V.rate j) := by
  classical
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp only [Walk.kernel, Fintype.sum_sum_type, productWalk, Sum.elim_inl, Sum.elim_inr,
    Equiv.prodCongr_apply]
  have hc (a b : ℝ) (hb : b ≠ 0) : b * (a/b) = a := by
    rw [mul_comm, div_mul_cancel₀ _ hb]
  by_cases hx : x₁ = y₁ <;> by_cases hy : x₂ = y₂ <;>
    simp [hx, hy, hc _ _ U.total_pos.ne', hc _ _ V.total_pos.ne']
  all_goals
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> rfl

end MarkovScattering.ParticleFamily
