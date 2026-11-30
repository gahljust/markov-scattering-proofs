import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Reconstruction of finite bilinear tree currents from scalar observations.
A context is an experiment with one free input. A nonsingular table of
resolved trees in contexts supplies a coordinate system for hidden currents. -/

namespace MarkovScattering.TreeTomography
noncomputable section
open Matrix

inductive Tree (A O : Type*) where
  | leaf (a : A)
  | node (o : O) (l r : Tree A O)

inductive Context (A O : Type*) where
  | hole
  | left (o : O) (c : Context A O) (r : Tree A O)
  | right (o : O) (l : Tree A O) (c : Context A O)

variable {A O K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def Context.fill : Context A O → Tree A O → Tree A O
  | .hole, t => t
  | .left o c r, t => .node o (c.fill t) r
  | .right o l c, t => .node o l (c.fill t)

structure Model (A O K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  prepare : A → V
  vertex : O → V →ₗ[K] V →ₗ[K] V
  out : V →ₗ[K] K

variable (M : Model A O K V)

def Model.state (M : Model A O K V) : Tree A O → V
  | .leaf a => M.prepare a
  | .node o l r => M.vertex o (M.state l) (M.state r)

def Model.reading (t : Tree A O) := M.out (M.state t)

def Model.contextMap (M : Model A O K V) : Context A O → (V →ₗ[K] V)
  | .hole => LinearMap.id
  | .left o c r => ((M.vertex o).flip (M.state r)).comp (M.contextMap c)
  | .right o l c => (M.vertex o (M.state l)).comp (M.contextMap c)

theorem Model.fill_state (c : Context A O) (t : Tree A O) :
    M.state (c.fill t) = M.contextMap c (M.state t) := by
  induction c with
  | hole => rfl
  | left o c r ih => simp [Context.fill,Model.state,Model.contextMap,ih]
  | right o l c ih => simp [Context.fill,Model.state,Model.contextMap,ih]

structure Frame (A O I : Type*) where
  tree : I → Tree A O
  test : I → Context A O

variable (f : Frame A O I) [Fintype I] [DecidableEq I]

def Frame.hankel (F : Tree A O → K) : Matrix I I K :=
  fun i j => F ((f.test i).fill (f.tree j))

def synthesis : (I → K) →ₗ[K] V :=
  ∑ j, (LinearMap.proj j).smulRight (M.state (f.tree j))

omit [DecidableEq I] in
private theorem synthesis_apply (x : I → K) : synthesis M f x = ∑ j, x j • M.state (f.tree j) := by
  simp [synthesis, LinearMap.sum_apply]

private def analysisMap : V →ₗ[K] (I → K) :=
  LinearMap.pi (fun i => M.out.comp (M.contextMap (f.test i)))

omit [DecidableEq I] in
private theorem analyse_synthesise (x : I → K) :
    analysisMap M f (synthesis M f x) = (f.hankel M.reading) *ᵥ x := by
  funext i
  change (M.out.comp (M.contextMap (f.test i))) (synthesis M f x) = _
  simp only [synthesis_apply,map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply]
  simp only [Matrix.mulVec,dotProduct,Frame.hankel,Model.reading,M.fill_state]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem synthesis_surjective [FiniteDimensional K V]
    (dimension : Module.finrank K V ≤ Fintype.card I) (regular : IsUnit (f.hankel M.reading).det) :
    Function.Surjective (synthesis M f) := by
  let H := f.hankel M.reading
  have h_inv (x : I → K) : H⁻¹ *ᵥ (H *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul H regular,Matrix.one_mulVec]
  have h_inj : Function.Injective (synthesis M f) := by
    intro x y he
    have hxy := congrArg (analysisMap M f) he
    simp only [analyse_synthesise] at hxy
    change H *ᵥ x = H *ᵥ y at hxy
    exact (h_inv x).symm.trans ((congrArg (fun z => H⁻¹ *ᵥ z) hxy).trans (h_inv y))
  have hdim : Module.finrank K (I → K) = Module.finrank K V := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective h_inj)
    simpa only [Module.finrank_fintype_fun_eq_card] using dimension
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp h_inj

private theorem synthesise_readings [FiniteDimensional K V]
    (dimension : Module.finrank K V ≤ Fintype.card I) (regular : IsUnit (f.hankel M.reading).det) (t : Tree A O) :
    synthesis M f ((f.hankel M.reading)⁻¹ *ᵥ (fun i => M.reading ((f.test i).fill t))) = M.state t := by
  have h : (fun i => M.reading ((f.test i).fill t)) = analysisMap M f (M.state t) := by
    funext i
    exact congrArg M.out (M.fill_state _ _)
  rw [h]
  obtain ⟨x,hx⟩ := synthesis_surjective M f dimension regular (M.state t)
  rw [← hx,analyse_synthesise,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ regular,Matrix.one_mulVec]

/-- These are all the scalar observations used for reconstruction. For r
frame indices, a leaf alphabet A and vertex alphabet O, at most
r² + r|A| + r³|O| + r readings suffice once this frame is known. -/
structure Data (A O I K : Type*) where
  H : Matrix I I K
  leaves : A → I → K
  grafts : O → I → I → I → K
  terminal : I → K

def Frame.data (F : Tree A O → K) : Data A O I K where
  H := f.hankel F
  leaves a i := F ((f.test i).fill (.leaf a))
  grafts o l r i := F ((f.test i).fill (.node o (f.tree l) (f.tree r)))
  terminal j := F (f.tree j)

def Data.coords (d : Data A O I K) : Tree A O → (I → K)
  | .leaf a => d.H⁻¹ *ᵥ d.leaves a
  | .node o l r => ∑ i, ∑ j, (d.coords l i * d.coords r j) • (d.H⁻¹ *ᵥ d.grafts o i j)

def Data.predict (d : Data A O I K) (t : Tree A O) := ∑ i, d.coords t i * d.terminal i

theorem Model.reconstruct_state [FiniteDimensional K V]
    (dimension : Module.finrank K V ≤ Fintype.card I) (regular : IsUnit (f.hankel M.reading).det) (t : Tree A O) :
    synthesis M f ((f.data M.reading).coords t) = M.state t := by
  induction t with
  | leaf a => exact synthesise_readings M f dimension regular (.leaf a)
  | node o l r hl hr =>
    let d := f.data M.reading
    change synthesis M f (∑ i, ∑ j, (d.coords l i * d.coords r j) • (d.H⁻¹ *ᵥ d.grafts o i j)) =
      M.vertex o (M.state l) (M.state r)
    have child (i j : I) : synthesis M f (d.H⁻¹ *ᵥ d.grafts o i j) =
        M.vertex o (M.state (f.tree i)) (M.state (f.tree j)) :=
      synthesise_readings M f dimension regular (.node o (f.tree i) (f.tree j))
    have expand (x y : I → K) : M.vertex o (synthesis M f x) (synthesis M f y) =
        ∑ i, ∑ j, (x i*y j) • M.vertex o (M.state (f.tree i)) (M.state (f.tree j)) := by
      rw [synthesis_apply M f x,synthesis_apply M f y]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_smul,Finset.smul_sum]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [← hl,← hr,expand]
    simp only [map_sum,map_smul,child]
    rfl

/-- All resolved trees, including arbitrarily high multiplicities, are
determined by the finite data for a tested full-rank frame. -/
theorem Model.predict_eq_reading [FiniteDimensional K V]
    (dimension : Module.finrank K V ≤ Fintype.card I) (regular : IsUnit (f.hankel M.reading).det) (t : Tree A O) :
    (f.data M.reading).predict t = M.reading t := by
  have h := congrArg M.out (M.reconstruct_state f dimension regular t)
  simpa only [synthesis_apply,map_sum,map_smul,smul_eq_mul,Data.predict,Frame.data,Model.reading] using h

/-- Two possibly different hidden state spaces agree on every resolved
tree if their calibration data agree and both satisfy the dimension bound. -/
theorem agreements_iff_finite_data {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (N : Model A O K W)
    (dM : Module.finrank K V ≤ Fintype.card I) (dN : Module.finrank K W ≤ Fintype.card I)
    (regular : IsUnit (f.hankel M.reading).det) :
    M.reading = N.reading ↔ f.data M.reading = f.data N.reading := by
  refine ⟨congrArg f.data,?_⟩
  intro he
  have hh : f.hankel M.reading = f.hankel N.reading := congrArg Data.H he
  have hr := hh ▸ regular
  funext t
  rw [← M.predict_eq_reading f dM regular,← N.predict_eq_reading f dN hr,he]

end
end MarkovScattering.TreeTomography
