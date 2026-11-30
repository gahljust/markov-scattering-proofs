import MarkovScattering.InteractionSymmetryTrace
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Character

/-! Shared-site character moments in a genuine finite first-hit chain equal
the dimensions of tensor-product intertwiner spaces. -/

namespace MarkovScattering.InteractionSymmetry.FiniteGroup

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped BigOperators
noncomputable section

section Uniform

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

def uniformWeight (_ : X) : ℝ := (Fintype.card X : ℝ)⁻¹

omit [DecidableEq X] in
theorem uniformWeight_pos (x : X) : 0 < uniformWeight x :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

omit [DecidableEq X] in
theorem uniformWeight_sum : ∑ x : X, uniformWeight x = 1 := by
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def uniformChain (x₀ : X) := refreshChain uniformWeight uniformWeight_pos uniformWeight_sum x₀

theorem uniformChain_trace (x₀ x y : X) :
    (uniformChain x₀).traceKernel (visible X) (observed x) (observed y) = uniformWeight y :=
  trace_refresh uniformWeight uniformWeight_pos uniformWeight_sum x₀ x y

/-- A complex-valued observable read out at the first positive visit to the
strict visible window of the positive two-copy chain. -/
def measuredExpectation (x₀ : X) (f : X → ℂ) : ℂ :=
  ∑ y : X, ((uniformChain x₀).traceKernel (visible X) (observed x₀) (observed y) : ℂ) * f y

theorem measuredExpectation_eq (x₀ : X) (f : X → ℂ) :
    measuredExpectation x₀ f = (Fintype.card X : ℂ)⁻¹ * ∑ y, f y := by
  simp only [measuredExpectation, uniformChain_trace, uniformWeight, Complex.ofReal_inv,
    Complex.ofReal_natCast, Finset.mul_sum]

end Uniform

section Characters

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def measuredFusion (A B C : FDRep ℂ G) : ℂ :=
  measuredExpectation (1 : G)
    (fun g => C.character g * (A.character g⁻¹ * B.character g⁻¹))

/-- The actual first-hit shared-site readout is the dimension of the space
of linear representation intertwiners from the tensor pair to the target. -/
theorem measuredFusion_eq_finrank (A B C : FDRep ℂ G) :
    measuredFusion A B C = (Module.finrank ℂ ((A ⊗ B) ⟶ C) : ℂ) := by
  letI : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [measuredFusion, measuredExpectation_eq]
  simpa only [invOf_eq_inv, smul_eq_mul, FDRep.char_tensor, Pi.mul_apply] using
    FDRep.scalar_product_char_eq_finrank_equivariant (A ⊗ B) C

/-- A zero measured fusion coefficient rules out every nonzero invariant
interaction tensor in this channel. -/
theorem measuredFusion_zero_iff (A B C : FDRep ℂ G) :
    measuredFusion A B C = 0 ↔ ∀ f : (A ⊗ B) ⟶ C, f = 0 := by
  rw [measuredFusion_eq_finrank, Nat.cast_eq_zero]
  rw [Module.finrank_zero_iff]
  exact subsingleton_iff_forall_eq 0

/-- An allowed fusion channel is detected by the actual first-hit readout. -/
theorem measuredFusion_ne_zero_of_intertwiner (A B C : FDRep ℂ G)
    (f : (A ⊗ B) ⟶ C) (hf : f ≠ 0) : measuredFusion A B C ≠ 0 :=
  fun hz => hf ((measuredFusion_zero_iff A B C).mp hz f)

def independentFusionReadout (A B C : FDRep ℂ G) : ℂ :=
  measuredExpectation ((1,1,1) : G × G × G)
    (fun g => C.character g.1 * (A.character g.2.1⁻¹ * B.character g.2.2⁻¹))

/-- Independent uniform sites multiply the individual averages. Hence when
one individual mean vanishes a nonzero intertwiner gives a strict
experimental distinction between shared and independently drawn sites. -/
theorem independentFusionReadout_eq (A B C : FDRep ℂ G) :
    independentFusionReadout A B C =
      measuredExpectation (1 : G) C.character *
      (measuredExpectation (1 : G) (fun g => A.character g⁻¹) *
       measuredExpectation (1 : G) (fun g => B.character g⁻¹)) := by
  simp only [independentFusionReadout, measuredExpectation_eq, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

theorem shared_detects_when_independent_zero (A B C : FDRep ℂ G)
    (hC : measuredExpectation (1 : G) C.character = 0)
    (f : (A ⊗ B) ⟶ C) (hf : f ≠ 0) :
    measuredFusion A B C ≠ independentFusionReadout A B C := by
  rw [independentFusionReadout_eq, hC, zero_mul]
  exact measuredFusion_ne_zero_of_intertwiner A B C f hf

/-- A uniform (G)-translation is a central Markov averaging operator. -/
def uniformTranslation (f : G → ℂ) (x : G) : ℂ :=
  measuredExpectation x (fun g => f (x*g))

theorem uniformTranslation_eq_mean (f : G → ℂ) (x : G) :
    uniformTranslation f x = measuredExpectation (1 : G) f := by
  simp only [uniformTranslation, measuredExpectation_eq]
  exact congrArg (fun z : ℂ => (Fintype.card G : ℂ)⁻¹ * z) (Equiv.sum_comp (Equiv.mulLeft x) f)

/-- Every zero-mean observable is a zero mode of the central uniform walk. -/
theorem uniformTranslation_zero_mode (f : G → ℂ) (hf : ∑ g, f g = 0) :
    uniformTranslation f = 0 := by
  funext x
  rw [uniformTranslation_eq_mean, measuredExpectation_eq, hf, mul_zero]
  rfl

/-- The lazy mixture of the identity and uniform translation is central and
strictly positive whenever the uniform component has positive weight. -/
def lazyUniformKernel (a : ℝ) (x y : G) : ℝ :=
  (if y=x then a else 0) + (1-a)*uniformWeight y

theorem lazyUniformKernel_biinvariant (a : ℝ) (u v x y : G) :
    lazyUniformKernel a (u*x*v) (u*y*v) = lazyUniformKernel a x y := by
  have he : u*y*v = u*x*v ↔ y=x :=
    ⟨fun h => mul_left_cancel (mul_right_cancel h), fun h => by rw [h]⟩
  simp [lazyUniformKernel, he, uniformWeight]

private theorem lazyUniformKernel_rows (a : ℝ) (x : G) : ∑ y, lazyUniformKernel a x y = 1 := by
  unfold lazyUniformKernel
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, uniformWeight_sum]
  simp

private theorem lazyUniformKernel_pos (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (x y : G) :
    0 < lazyUniformKernel a x y := by
  apply add_pos_of_nonneg_of_pos
  · by_cases h : y=x <;> simp [h, ha]
  · exact mul_pos (sub_pos.mpr ha') (uniformWeight_pos y)

/-- A positive, stationary finite chain for the central lazy translation. -/
def lazyUniformChain (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) : FiniteReturn.RootedChain G where
  P := lazyUniformKernel a
  root := 1
  mass _ := 1
  nonneg x y := (lazyUniformKernel_pos a ha ha' x y).le
  rowSum := lazyUniformKernel_rows a
  positive _ := zero_lt_one
  stationary y := by
    simp only [one_mul]
    have h (x : G) : lazyUniformKernel a x y = lazyUniformKernel a y x := by
      unfold lazyUniformKernel
      by_cases h : x=y
      · simp [h]
      · simp [h, Ne.symm h, uniformWeight]
    simp_rw [h]
    exact lazyUniformKernel_rows a y
  toRoot x := Relation.ReflTransGen.single (lazyUniformKernel_pos a ha ha' x 1)

/-- The actual positive central walk gives the holding-weight eigenvalue
on every nonconstant zero-mean mode, including invariant-free characters. -/
theorem lazyUniformChain_zero_mean_mode (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (f : G → ℂ) (hf : ∑ g, f g = 0) (x : G) :
    (∑ y, ((lazyUniformChain a ha ha').P x y : ℂ) * f y) = (a : ℂ) * f x := by
  change (∑ y, (lazyUniformKernel a x y : ℂ) * f y) = _
  unfold lazyUniformKernel
  simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  have h (y : G) : ((if y=x then a else 0 : ℝ) : ℂ) * f y =
      if y=x then (a : ℂ) * f x else 0 := by
    by_cases hy : y=x <;> simp [hy]
  simp_rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.ofReal_mul,
    uniformWeight, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc, ← Finset.mul_sum,
    hf, mul_zero, add_zero]

end Characters
end
end MarkovScattering.InteractionSymmetry.FiniteGroup
