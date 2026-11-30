import MarkovScattering.WordGeometry
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MarkovScattering.WordGeometry

open WordChain

variable {m : ℕ} {K : Type*} [Field K]

private def coordinateSum (S : Finset (Fin m)) : (Fin m → K) →ₗ[K] K :=
  ∑ a ∈ S, LinearMap.proj a

@[simp] private theorem coordinateSum_apply (S : Finset (Fin m)) (y : Fin m → K) :
    coordinateSum S y = ∑ a ∈ S, y a := by simp [coordinateSum]

private def moveResponse (C : K) (w v : State m) : (Fin m → K) →ₗ[K] K :=
  if Child v w then ((m : K) * C)⁻¹ • coordinateSum (letters w) else 0

private theorem moves_add (c : Finset (Fin m) → K) (p q : Fin m → K) (w v : State m) :
    moves (slack c (q + p)) (scale c) w v =
      moveResponse (scale c) w v q + moves (slack c p) (scale c) w v := by
  by_cases h : Child v w
  · simp only [moves, moveResponse, h, if_pos, eraseRate, slack, Pi.add_apply,
      LinearMap.smul_apply, coordinateSum_apply, smul_eq_mul, Finset.sum_add_distrib,
      div_eq_mul_inv]
    ring
  · simp [moves, moveResponse, h]

private noncomputable def kernelResponse (C : K) :
    (Fin m → K) →ₗ[K] (State m → State m → K) :=
  LinearMap.pi fun w => LinearMap.pi fun v =>
    moveResponse C w v - (if w = v then ∑ u, moveResponse C w u else 0)

/-- The kinematic parameters map affinely to the transition kernel with fixed interval
weights. The diagonal incorporates the variation of the off-diagonal row sum. -/
noncomputable def affineKernel (c : Finset (Fin m) → K) :
    (Fin m → K) →ᵃ[K] (State m → State m → K) where
  toFun y := kernel (slack c y) (scale c)
  linear := kernelResponse (scale c)
  map_vadd' p q := by
    funext w v
    change kernel (slack c (q + p)) (scale c) w v =
      kernelResponse (scale c) q w v + kernel (slack c p) (scale c) w v
    simp only [kernel, kernelResponse, LinearMap.pi_apply, moves_add, Finset.sum_add_distrib,
      LinearMap.sub_apply]
    split_ifs <;> simp only [LinearMap.sum_apply, LinearMap.zero_apply] <;> ring

@[simp] theorem affineKernel_apply (c : Finset (Fin m) → K) (y : Fin m → K) :
    affineKernel c y = kernel (slack c y) (scale c) := rfl

/-- The positive slice's affine hyperplane. -/
noncomputable def slice (c : Finset (Fin m) → K) : AffineSubspace K (Fin m → K) where
  carrier := {y | ∑ a, y a = scale c}
  smul_vsub_vadd_mem' t p q r hp hq hr := by
    change ∑ a, (t * (p a - q a) + r a) = scale c
    change ∑ a, p a = scale c at hp
    change ∑ a, q a = scale c at hq
    change ∑ a, r a = scale c at hr
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp, hq, hr,
      sub_self, mul_zero, zero_add]

@[simp] theorem mem_slice (c : Finset (Fin m) → K) (y : Fin m → K) :
    y ∈ slice c ↔ ∑ a, y a = scale c := Iff.rfl

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Singleton erasures recover the original adjacent coordinates from the kernel. -/
theorem affineKernel_injective (c : Finset (Fin m) → K) (hm : 2 ≤ m)
    (hC : 0 < scale c) : Function.Injective (affineKernel c) := by
  intro y z h
  funext a
  have hm₀ : 0 < m := by omega
  let w := extend (root hm₀) a (by simp [root]) (by simp [root]; omega)
  have hChild : Child (root hm₀) w := child_extend ..
  have he := congrFun (congrFun h w) (root hm₀)
  rw [affineKernel_apply, affineKernel_apply,
    kernel_erase _ _ hChild, kernel_erase _ _ hChild] at he
  have hLetters : letters w = {a} := by simp [letters, w, extend, root]
  simp only [eraseRate, hLetters, slack_singleton] at he
  have hn : (m : K) * scale c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm₀.ne') hC.ne'
  exact (div_left_inj' hn).mp he

/-- The row-stochastic kernels on the finite word state space. -/
def stochasticRegion (m : ℕ) : Set (State m → State m → K) :=
  {Q | (∀ w v, 0 ≤ Q w v) ∧ ∀ w, ∑ v, Q w v = 1}

/-- The affine image of the kinematic slice cuts out exactly the image of the ABHY
region inside the row-stochastic kernels. -/
theorem affine_section (c : Finset (Fin m) → K) (hm : 2 ≤ m)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) :
    ((slice c).map (affineKernel c) : Set (State m → State m → K)) ∩ stochasticRegion m =
      affineKernel c '' {y | y ∈ slice c ∧ InRegion c y} := by
  ext Q
  constructor
  · rintro ⟨hImage, hStochastic, _⟩
    obtain ⟨y, hy, rfl⟩ := AffineSubspace.mem_map.mp hImage
    exact ⟨y, ⟨hy, (kernel_nonneg_iff_region c y hm hc ((mem_slice c y).mp hy)).mp
      hStochastic⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hR⟩, rfl⟩
    exact ⟨AffineSubspace.mem_map_of_mem _ hy,
      (kernel_nonneg_iff_region c y hm hc ((mem_slice c y).mp hy)).mpr hR,
      kernel_sum _ _⟩

end Ordered

end MarkovScattering.WordGeometry
