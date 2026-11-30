import MarkovScattering.WordCanonicalForm

/-! # Transport of the canonical form to transition matrices -/

namespace MarkovScattering.WordCanonicalForm

open WordGeometry WordChain WordResidue
open Filter
open scoped Topology BigOperators

noncomputable section

variable {m : ℕ}

private def singletonChild (hm : 2 ≤ m) (i : Fin m) : State m :=
  extend (root (by omega)) i (by simp [root]) (by simp [root]; omega)

def rawKernelReadout (hm : 2 ≤ m) :
    (State m → State m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun i =>
    ((LinearMap.proj (R := ℝ) (φ := fun _ : State m => ℝ) (root (by omega))).comp
      (LinearMap.proj (singletonChild hm i)))

/-- Singleton erase probabilities give a linear coordinate readout from
transition matrices, with the exact stochastic normalization. -/
def kernelReadout (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m) :
    (State m → State m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  ((m : ℝ) * scale c) • rawKernelReadout hm

theorem kernelReadout_affineKernel (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hC : 0 < scale c) (y : Fin m → ℝ) :
    kernelReadout c hm (affineKernel c y) = y := by
  funext i
  have hm₀ : 0 < m := by omega
  have hChild : Child (root hm₀) (singletonChild hm i) := child_extend ..
  have hLetters : letters (singletonChild hm i) = {i} := by
    simp [letters, singletonChild, extend, root]
  change (m * scale c) * affineKernel c y (singletonChild hm i) (root hm₀) = y i
  rw [affineKernel_apply, kernel_erase _ _ hChild]
  simp only [eraseRate, hLetters, slack_singleton]
  rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr hm₀.ne') hC.ne')]

/-- The same recovery is exact on tangent vectors of the affine image. -/
theorem kernelReadout_linear (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hC : 0 < scale c) :
    (kernelReadout c hm).comp (affineKernel c).linear = LinearMap.id := by
  apply LinearMap.ext
  intro v
  have h := congrArg (kernelReadout c hm)
    ((affineKernel c).map_vadd (0 : Fin m → ℝ) v)
  simpa only [vadd_eq_add, add_zero, map_add, kernelReadout_affineKernel c hm hC,
    LinearMap.comp_apply, LinearMap.id_apply] using h.symm

abbrev KernelForm (A : Anchors m) :=
  AlternatingMap ℝ (State m → State m → ℝ) ℝ (Parent A)

theorem stochasticVolume_rawCoordinates (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (A : Anchors m) :
    (sliceVolume A).compLinearMap (kernelReadout c hm) =
      (((m : ℝ) * scale c) ^ (m - 1)) •
        (sliceVolume A).compLinearMap (rawKernelReadout hm) := by
  ext v
  let V : Matrix (Parent A) (Parent A) ℝ :=
    Matrix.of fun j => project A (rawKernelReadout hm (v j))
  have h : (fun j => project A (kernelReadout c hm (v j))) =
      (((m : ℝ) * scale c) • V : Matrix (Parent A) (Parent A) ℝ) := by
    funext j i
    change project A (((m : ℝ) * scale c) • rawKernelReadout hm (v j)) i = _
    rw [LinearMap.map_smul]
    rfl
  change Matrix.det (fun j => project A (kernelReadout c hm (v j))) =
    ((m : ℝ) * scale c) ^ (m - 1) * Matrix.det V
  rw [h, Matrix.det_smul, parent_card]

/-- A representative on ambient kernel space of the transported form. Its
restriction to the stochastic affine section uses the singleton readout. -/
def stochasticForm (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m) (A : Anchors m)
    (P : State m → State m → ℝ) : KernelForm A :=
  (kinematicForm c A (kernelReadout c hm P)).compLinearMap (kernelReadout c hm)

theorem stochasticForm_pullback (c : Finset (Fin m) → ℝ) (hm : 2 ≤ m)
    (hC : 0 < scale c) (A : Anchors m) (y : Fin m → ℝ) :
    (stochasticForm c hm A (affineKernel c y)).compLinearMap (affineKernel c).linear =
      kinematicForm c A y := by
  change (kinematicForm c A (kernelReadout c hm (affineKernel c y))).compLinearMap
    ((kernelReadout c hm).comp (affineKernel c).linear) = _
  rw [kernelReadout_affineKernel c hm hC, kernelReadout_linear c hm hC]
  rfl

/-- Along the actual stochastic section, this pullback evaluates to the
top form measured by the normalized return. -/
theorem stochasticForm_pullback_eq_observation (hm : 2 ≤ m)
    (c : Finset (Fin m) → ℝ) (A : Anchors m) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hy : ∑ i, y i = scale c) (hi : InInterior c y) :
    (stochasticForm c hm A (affineKernel c y)).compLinearMap (affineKernel c).linear =
      observationForm hm c A y hc hy hi := by
  rw [stochasticForm_pullback c hm (scale_pos c hm hc), observationForm_eq_kinematicForm]

/-- The transported residue is measured directly on tangent frames of the
stochastic image of the kinematic slice. -/
theorem stochasticForm_tendsto_facet_residue {T : Type*} {f : Filter T}
    (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (A : Anchors m)
    (y : T → Fin m → ℝ) (y₀ : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∀ a, ∑ i, y a i = scale c) (hi : ∀ a, InInterior c (y a))
    (hY : ∀ i, Tendsto (fun a => y a i) f (𝓝 (y₀ i)))
    (hI : Interval A.J) (hZero : slack c y₀ A.J = 0) (hR : InRegion c y₀)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ A.J → 0 < slack c y₀ I)
    (v : Facet A → Facet A → ℝ) :
    Tendsto
      (fun a => slack c (kernelReadout c hm (affineKernel c (y a))) A.J *
        stochasticForm c hm A (affineKernel c (y a))
          (fun j => (affineKernel c).linear (tangentLift A (normalFirstFrame v j)))) f
      (𝓝 (channelResidueForm c A y₀ v)) := by
  have h := observationForm_tendsto_facet_residue hm c A y y₀ hc hsum hi hY hI hZero hR hRest v
  convert h using 1
  funext a
  rw [kernelReadout_affineKernel c hm (scale_pos c hm hc)]
  congr 1
  have he := congrArg (fun F : SliceForm A => F (fun j => tangentLift A (normalFirstFrame v j)))
    (stochasticForm_pullback_eq_observation hm c A (y a) hc (hsum a) (hi a))
  exact he

end
end MarkovScattering.WordCanonicalForm
