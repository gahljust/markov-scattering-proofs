import MarkovScattering.InteractionSymmetryE8Transfer

/-! Identifiability of ordered E8 representation factors from unlabelled
one-step observations on the physical spin sectors. -/

namespace MarkovScattering.InteractionSymmetry.E8

open ParticleFamily.E8
open scoped BigOperators

noncomputable section

private theorem isolate_in_fixed_chart (i : Fin 4) :
    ∃ x : ParticleD5.Spinor,
      ∀ j : Fin 4, j ≠ i → ParticleD5.reflect j x ≠ ParticleD5.reflect i x := by
  have h : ∀ i : Fin 4, ∃ x : ParticleD5.Spinor,
      ∀ j : Fin 4, j ≠ i → ParticleD5.reflect j x ≠ ParticleD5.reflect i x := by decide
  exact h i

/-- Calibration preparations can be chosen independently of all four rates.
The same preparations work simultaneously in every family. -/
theorem generator_fixed_calibration (hand : Bool) (i : Fin 4) :
    ∃ x y : ParticleD5.Spinor, ∀ (r : Fin 4 → ℝ) (h : ∀ i, 0 < r i) (a : Fin 3),
      (physicalLeviWalk hand r h).kernel
        ((physicalSpinEquiv hand).symm (x,a)) ((physicalSpinEquiv hand).symm (y,a)) =
        r i / (∑ j, r j) := by
  classical
  obtain ⟨x,hx⟩ := isolate_in_fixed_chart i
  refine ⟨x,ParticleD5.reflect i x,?_⟩
  intro r h a
  rw [physical_kernel_block, if_pos rfl]
  unfold ParticleWalk.Walk.kernel
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [if_pos (show (ParticleD5.walk r h).reflection i x = ParticleD5.reflect i x from rfl)]
    rfl
  · intro j _ hj
    rw [if_neg (show (ParticleD5.walk r h).reflection j x ≠
      ParticleD5.reflect i x from hx j hj)]
  · simp

def normalizedRates (r : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => r i / ∑ j, r j

/-- The true observable one-step kernel identifies all four rate ratios
exactly. The common scale of the rate table is unobservable. -/
theorem physical_kernel_eq_iff_normalizedRates (hand : Bool) (r s : Fin 4 → ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    (physicalLeviWalk hand r hr).kernel = (physicalLeviWalk hand s hs).kernel ↔
      normalizedRates r = normalizedRates s := by
  constructor
  · intro h
    funext i
    obtain ⟨x,y,hp⟩ := generator_fixed_calibration hand i
    have he := congrFun (congrFun h ((physicalSpinEquiv hand).symm (x,0)))
      ((physicalSpinEquiv hand).symm (y,0))
    rw [hp r hr 0, hp s hs 0] at he
    exact he
  · intro h
    funext x y
    rw [← sum_unit_insertions (physicalLeviWalk hand r hr) (physicalMatter hand) x y,
      ← sum_unit_insertions (physicalLeviWalk hand s hs) (physicalMatter hand) x y]
    apply Finset.sum_congr rfl
    intro i _
    change (if y = physicalLevi hand i x then normalizedRates r i * 1 else 0) =
      (if y = physicalLevi hand i x then normalizedRates s i * 1 else 0)
    rw [h]

/-- The same observable kernel predicts all dressed line transfers, once the
diagonal matter weights of the insertions are specified. -/
theorem physical_orderedTransfer_eq_of_kernel_eq (hand : Bool) (r s : Fin 4 → ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (h : (physicalLeviWalk hand r hr).kernel = (physicalLeviWalk hand s hs).kernel)
    (us : List Insertion) (x y : PhysicalSpin hand) :
    orderedTransfer (physicalLeviWalk hand r hr) (physicalMatter hand) us x y =
      orderedTransfer (physicalLeviWalk hand s hs) (physicalMatter hand) us x y := by
  have hnorm := (physical_kernel_eq_iff_normalizedRates hand r s hr hs).mp h
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    rw [orderedTransfer_cons, orderedTransfer_cons]
    change normalizedRates r u.generator *
      u.weight (physicalMatter hand (physicalLevi hand u.generator x)) *
      orderedTransfer (physicalLeviWalk hand r hr) (physicalMatter hand) us
        (physicalLevi hand u.generator x) y =
      normalizedRates s u.generator *
      u.weight (physicalMatter hand (physicalLevi hand u.generator x)) *
      orderedTransfer (physicalLeviWalk hand s hs) (physicalMatter hand) us
        (physicalLevi hand u.generator x) y
    rw [hnorm, ih]

end
end MarkovScattering.InteractionSymmetry.E8
