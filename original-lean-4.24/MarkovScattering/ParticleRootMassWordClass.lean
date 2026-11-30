import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite certificates for equality of word observations

Only the stated linear observation and generators are compared. The argument
does not require eigenspaces, simplicity of modes, or a choice of eigenvectors.
-/

namespace MarkovScattering.ParticleRootMass.WordClass

open Module

section Linear

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def evaluate (T : I → V →ₗ[K] V) (e : V) : List I → V
  | [] => e
  | a :: w => T a (evaluate T e w)

def Stable (T : I → V →ₗ[K] V) (S : Submodule K V) : Prop :=
  ∀ a v, v ∈ S → T a v ∈ S

theorem all_words_mem (T : I → V →ₗ[K] V) (e : V) (S : Submodule K V)
    (he : e ∈ S) (hS : Stable T S) (w : List I) : evaluate T e w ∈ S := by
  induction w with
  | nil => exact he
  | cons a w ih => exact hS a _ ih

/-- Test a finite list of spanning words, and check identity and each
generator on that span. Vanishing then extends to all measured words. -/
theorem finite_certificate (T : I → V →ₗ[K] V) (e : V) (compare : V →ₗ[K] K)
    (sample : List (List I))
    (he : e ∈ Submodule.span K (evaluate T e '' {w | w ∈ sample}))
    (closed : ∀ a w, w ∈ sample →
      T a (evaluate T e w) ∈ Submodule.span K (evaluate T e '' {w | w ∈ sample}))
    (agree : ∀ w ∈ sample, compare (evaluate T e w) = 0) :
    ∀ w, compare (evaluate T e w) = 0 := by
  let S := Submodule.span K (evaluate T e '' {w | w ∈ sample})
  have hS : Stable T S := by
    intro a v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact closed a w hw
    | zero => simp [S.zero_mem]
    | add x y hx hy ihx ihy => simpa only [map_add] using S.add_mem ihx ihy
    | smul c x hx ih => simpa only [map_smul] using S.smul_mem c ih
  have hker : S ≤ LinearMap.ker compare :=
    Submodule.span_le.mpr (by
      rintro _ ⟨w, hw, rfl⟩
      exact LinearMap.mem_ker.mpr (agree w hw))
  intro w
  exact LinearMap.mem_ker.mp (hker (all_words_mem T e S he hS w))

def depthSpan (T : I → V →ₗ[K] V) (e : V) (n : ℕ) : Submodule K V :=
  Submodule.span K (evaluate T e '' {w | w.length ≤ n})

theorem depthSpan_mono (T : I → V →ₗ[K] V) (e : V) : Monotone (depthSpan T e) := by
  intro m n h
  exact Submodule.span_mono (Set.image_mono (fun _ hw => le_trans hw h))

theorem initial_mem (T : I → V →ₗ[K] V) (e : V) (n : ℕ) : e ∈ depthSpan T e n :=
  Submodule.subset_span ⟨[], Nat.zero_le n, rfl⟩

theorem stable_of_depth_eq (T : I → V →ₗ[K] V) (e : V) (n : ℕ)
    (h : depthSpan T e n = depthSpan T e (n + 1)) : Stable T (depthSpan T e n) := by
  intro a v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [h]
    exact Submodule.subset_span ⟨a :: w, Nat.succ_le_succ hw, rfl⟩
  | zero => simp
  | add x y hx hy ihx ihy => simpa only [map_add] using (depthSpan T e n).add_mem ihx ihy
  | smul c x hx ih => simpa only [map_smul] using (depthSpan T e n).smul_mem c ih

theorem stable_depthSpan_le (T : I → V →ₗ[K] V) (e : V) {n : ℕ}
    (h : Stable T (depthSpan T e n)) (m : ℕ) :
    depthSpan T e m ≤ depthSpan T e n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, _, rfl⟩
  exact all_words_mem T e _ (initial_mem T e n) h w

/-- A nonzero initial vector already contributes one dimension at depth zero.
The span can strictly grow at most D−1 more times in dimension D. -/
theorem stable_at_dimension_sub_one [FiniteDimensional K V]
    (T : I → V →ₗ[K] V) (e : V) (he : e ≠ 0) :
    Stable T (depthSpan T e (finrank K V - 1)) := by
  let D := finrank K V
  let S := depthSpan T e
  have positive (n : ℕ) : 0 < finrank K (S n) := by
    let v : S n := ⟨e, initial_mem T e n⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, fun h => he (congrArg Subtype.val h)⟩
  have bound (n : ℕ) : finrank K (S n) ≤ D := Submodule.finrank_le _
  by_contra hn
  let N := D - 1
  have grow (n : ℕ) (hn' : n ≤ N) : finrank K (S n) < finrank K (S (n + 1)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (depthSpan_mono T e (Nat.le_succ n)) ?_
    intro eq
    have hs := stable_of_depth_eq T e n eq
    have heq : S n = S N := le_antisymm (depthSpan_mono T e hn') (stable_depthSpan_le T e hs N)
    apply hn
    change Stable T (S N)
    rwa [← heq]
  have lower : ∀ n ≤ N + 1, n + 1 ≤ finrank K (S n) := by
    intro n
    induction n with
    | zero => intro _; exact positive 0
    | succ n ih =>
      intro hn'
      have s₁ := ih (by omega)
      have s₂ := grow n (by omega)
      omega
  have h₀ := positive 0
  have h₁ := bound 0
  have h₂ := lower (N + 1) (by omega)
  have h₃ := bound (N + 1)
  omega

theorem agree_all_of_dimension_test [FiniteDimensional K V]
    (T : I → V →ₗ[K] V) (e : V) (he : e ≠ 0) (compare : V →ₗ[K] K)
    (agree : ∀ w : List I, w.length ≤ finrank K V - 1 → compare (evaluate T e w) = 0) :
    ∀ w, compare (evaluate T e w) = 0 := by
  let n := finrank K V - 1
  have hker : depthSpan T e n ≤ LinearMap.ker compare :=
    Submodule.span_le.mpr (by
      rintro _ ⟨w, hw, rfl⟩
      exact LinearMap.mem_ker.mpr (agree w hw))
  intro w
  exact LinearMap.mem_ker.mp (hker (all_words_mem T e _ (initial_mem T e n)
    (stable_at_dimension_sub_one T e he) w))

end Linear

section Matrices

open Matrix

variable {I n : Type*} [Fintype n] [DecidableEq n]

abbrev ComplexMatrix (n : Type*) := Matrix n n ℂ

/-- The same letter acts separately in the two systems, without assuming
commutativity, simultaneous diagonalizability, or spectral simplicity. -/
def pairedUpdate (A B : I → ComplexMatrix n) (a : I) :
    ComplexMatrix n × ComplexMatrix n →ₗ[ℂ] ComplexMatrix n × ComplexMatrix n where
  toFun x := (A a * x.1, B a * x.2)
  map_add' _ _ := Prod.ext (Matrix.mul_add _ _ _) (Matrix.mul_add _ _ _)
  map_smul' _ _ := Prod.ext (Matrix.mul_smul _ _ _) (Matrix.mul_smul _ _ _)

def traceDifference : ComplexMatrix n × ComplexMatrix n →ₗ[ℂ] ℂ where
  toFun x := x.1.trace - x.2.trace
  map_add' x y := by simp [Matrix.trace_add]; abel
  map_smul' c x := by simp [Matrix.trace_smul, mul_sub]

theorem paired_evaluate (A B : I → ComplexMatrix n) (w : List I) :
    evaluate (pairedUpdate A B) (1, 1) w = ((w.map A).prod, (w.map B).prod) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [evaluate, ih]; rfl

/-- Soundness of a rank certificate supplied as explicit spanning words
and checked images of just their generators. -/
theorem matrix_trace_certificate (A B : I → ComplexMatrix n) (sample : List (List I))
    (identity : (1, 1) ∈ Submodule.span ℂ
      (evaluate (pairedUpdate A B) (1, 1) '' {w | w ∈ sample}))
    (closed : ∀ a w, w ∈ sample →
      pairedUpdate A B a (evaluate (pairedUpdate A B) (1, 1) w) ∈
        Submodule.span ℂ (evaluate (pairedUpdate A B) (1, 1) '' {v | v ∈ sample}))
    (agree : ∀ w ∈ sample, (w.map A).prod.trace = (w.map B).prod.trace) :
    ∀ w : List I, (w.map A).prod.trace = (w.map B).prod.trace := by
  have h := finite_certificate (pairedUpdate A B) (1, 1) traceDifference sample
    identity closed (fun w hw => by
      rw [paired_evaluate]
      exact sub_eq_zero.mpr (agree w hw))
  intro w
  specialize h w
  rw [paired_evaluate] at h
  exact sub_eq_zero.mp h

/-- For a fixed set of measured letters and nonempty finite site index, it
suffices to compare all traces through depth 2d²−1. -/
theorem matrix_trace_equivalence [Nonempty n] (A B : I → ComplexMatrix n)
    (agree : ∀ w : List I, w.length ≤ 2 * (Fintype.card n)^2 - 1 →
      (w.map A).prod.trace = (w.map B).prod.trace) :
    ∀ w : List I, (w.map A).prod.trace = (w.map B).prod.trace := by
  have hr : finrank ℂ (ComplexMatrix n × ComplexMatrix n) = 2 * (Fintype.card n)^2 := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one, pow_two, two_mul]
  have he : ((1, 1) : ComplexMatrix n × ComplexMatrix n) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty n›
    intro h
    have h' := congrArg (fun x : ComplexMatrix n × ComplexMatrix n => x.1 i i) h
    simp at h'
  have hall := agree_all_of_dimension_test (pairedUpdate A B) (1, 1) he traceDifference
    (by
      intro w hw
      rw [paired_evaluate]
      exact sub_eq_zero.mpr (agree w (by rwa [hr] at hw)))
  intro w
  specialize hall w
  rw [paired_evaluate] at hall
  exact sub_eq_zero.mp hall

theorem three_family_trace_equivalence (A B : I → ComplexMatrix (Fin 3))
    (agree : ∀ w : List I, w.length ≤ 17 → (w.map A).prod.trace = (w.map B).prod.trace) :
    ∀ w : List I, (w.map A).prod.trace = (w.map B).prod.trace :=
  matrix_trace_equivalence A B (by simpa using agree)

end Matrices
end MarkovScattering.ParticleRootMass.WordClass
