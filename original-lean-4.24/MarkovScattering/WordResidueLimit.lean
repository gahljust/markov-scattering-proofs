import MarkovScattering.WordResidue
import MarkovScattering.PlanarTrace
import MarkovScattering.WordFacetWitness
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid

open scoped BigOperators Topology
open Filter

namespace MarkovScattering.WordResidue

variable {V A : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem tendsto_inverse_product {f : Filter A}
    (D : A → Finset V → ℝ) (D₀ : Finset V → ℝ) (p : List (Finset V))
    (hD : ∀ U ∈ p, Tendsto (fun a => D a U) f (𝓝 (D₀ U)))
    (hN : ∀ U ∈ p, D₀ U ≠ 0) :
    Tendsto (fun a => (p.map fun U => (D a U)⁻¹).prod) f
      (𝓝 (p.map fun U => (D₀ U)⁻¹).prod) := by
  induction p with
  | nil => exact tendsto_const_nhds
  | cons U p ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ((hD U (List.mem_cons_self ..)).inv₀ (hN U (List.mem_cons_self ..))).mul
      (ih (fun W hw => hD W (List.mem_cons_of_mem U hw))
        (fun W hw => hN W (List.mem_cons_of_mem U hw)))

private theorem tendsto_regularWeight {f : Filter A}
    (D : A → Finset V → ℝ) (D₀ : Finset V → ℝ) (S J : Finset V)
    (hD : ∀ U, Tendsto (fun a => D a U) f (𝓝 (D₀ U)))
    (hN : ∀ U, U.Nonempty → U ⊂ S → U ≠ J → D₀ U ≠ 0)
    (l : List V) (hl : l ∈ orders S) :
    Tendsto (fun a => regularWeight (D a) J l.tail) f
      (𝓝 (regularWeight D₀ J l.tail)) := by
  unfold regularWeight
  apply tendsto_inverse_product
  · exact fun U _ => hD U
  · intro U hU
    obtain ⟨hU, hNe⟩ := List.mem_filter.mp hU
    obtain ⟨hn, hp⟩ := prefixSets_tail_proper hl hU
    exact hN U hn hp (of_decide_eq_true hNe)

/-- Multiplying by the vanishing channel has a limit at a point of a single
channel pole, with the other proper subset slacks converging to nonzero values. -/
theorem tendsto_channel_mul_rootOrderSum {f : Filter A}
    (D : A → Finset V → ℝ) (D₀ : Finset V → ℝ) {S J : Finset V}
    (hJ : J.Nonempty) (hProper : J ⊂ S)
    (hD : ∀ U, Tendsto (fun a => D a U) f (𝓝 (D₀ U))) (hZero : D₀ J = 0)
    (hN : ∀ U, U.Nonempty → U ⊂ S → U ≠ J → D₀ U ≠ 0)
    (hEv : ∀ᶠ a in f, D a J ≠ 0) :
    Tendsto (fun a => D a J * rootOrderSum (D a) S) f
      (𝓝 (rootOrderSum D₀ J * rootOrderSum (contractedSlack D₀ J) (S \ J))) := by
  classical
  rw [← poleCoefficient_eq_product D₀ hJ hProper, poleCoefficient, Finset.sum_filter]
  let g (l : List V) (a : A) : ℝ := if J ∈ prefixSets l.tail then regularWeight (D a) J l.tail
    else D a J * regularWeight (D a) J l.tail
  have hLimit : Tendsto (fun a => ∑ l ∈ orders S, g l a) f
      (𝓝 (∑ l ∈ orders S, if J ∈ prefixSets l.tail then regularWeight D₀ J l.tail else 0)) := by
    apply tendsto_finset_sum
    intro l hl
    by_cases hp : J ∈ prefixSets l.tail
    · simpa only [g, if_pos hp] using tendsto_regularWeight D D₀ S J hD hN l hl
    · simpa only [g, if_neg hp, hZero, zero_mul] using
        (hD J).mul (tendsto_regularWeight D D₀ S J hD hN l hl)
  apply hLimit.congr'
  filter_upwards [hEv] with a ha
  unfold rootOrderSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l hl =>
    (channel_mul_orderWeight (D a) J l.tail ((mem_orders _ _).mp hl).1.tail ha).symm

/-- Scalar residue of the planar tree amplitude along convergent nondegenerate
kinematics. The factorization uses the slack restricted to the channel and
the slack evaluated after adjoining that channel to the outside gaps. -/
theorem tendsto_channel_mul_amplitude {m : ℕ} {f : Filter A}
    (D : A → Finset (Fin m) → ℝ) (D₀ : Finset (Fin m) → ℝ) {S J : Finset (Fin m)}
    (hS : WordGeometry.Interval S) (hJ : J.Nonempty) (hProper : J ⊂ S)
    (hD : ∀ U, Tendsto (fun a => D a U) f (𝓝 (D₀ U))) (hZero : D₀ J = 0)
    (hN : ∀ U, U.Nonempty → U ⊂ S → U ≠ J → D₀ U ≠ 0)
    (hEv : ∀ᶠ a in f, AdditiveOn (WordGeometry.lineGraph m) (D a) S ∧
      ∀ U, U ⊂ S → U.Nonempty → D a U ≠ 0) :
    Tendsto (fun a => D a J * WordPlanarTrees.amplitude (D a) S) f
      (𝓝 (rootOrderSum D₀ J * rootOrderSum (contractedSlack D₀ J) (S \ J))) := by
  apply (tendsto_channel_mul_rootOrderSum D D₀ hJ hProper hD hZero hN
    (hEv.mono fun a ha => ha.2 J hProper hJ)).congr'
  filter_upwards [hEv] with a ha
  rw [WordPlanarTrees.rootOrderSum_eq_amplitude (D a) S hS ha.1 (fun U => ha.2 U)]

open WordGeometry

/-- The normalized first-return excess has the scalar channel residue along any
family in the interior approaching a point of exactly one facet. -/
theorem tendsto_facet_mul_normalized_return {m : ℕ} {f : Filter A}
    (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : A → Fin m → ℝ) (y₀ : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∀ a, ∑ i, y a i = scale c) (hi : ∀ a, InInterior c (y a))
    (hY : ∀ i, Tendsto (fun a => y a i) f (𝓝 (y₀ i)))
    {J : Finset (Fin m)} (hJ : J.Nonempty) (hProper : J ≠ Finset.univ)
    (hZero : slack c y₀ J = 0) (hR : InRegion c y₀)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y₀ I) :
    Tendsto (fun a => slack c (y a) J *
      ((planarReturn hm c (y a) hc (hsum a) (hi a) - 1) / scale c ^ (m - 1))) f
      (𝓝 (rootOrderSum (slack c y₀) J *
        rootOrderSum (contractedSlack (slack c y₀) J) (Finset.univ \ J))) := by
  have hp : J ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, hProper⟩
  have hD (U : Finset (Fin m)) : Tendsto (fun a => slack c (y a) U) f (𝓝 (slack c y₀ U)) := by
    unfold slack
    exact (tendsto_finset_sum U fun i _ => hY i).sub tendsto_const_nhds
  have hN (U : Finset (Fin m)) (hn : U.Nonempty) (hp : U ⊂ Finset.univ) (hne : U ≠ J) :
      slack c y₀ U ≠ 0 :=
    (other_subset_pos_of_single_facet c y₀ J hR hRest U hn hp.ne hne).ne'
  have hEv : ∀ᶠ a in f, AdditiveOn (lineGraph m) (slack c (y a)) Finset.univ ∧
      ∀ U, U ⊂ Finset.univ → U.Nonempty → slack c (y a) U ≠ 0 := by
    exact Filter.Eventually.of_forall fun a =>
      ⟨slack_additive c (y a), fun U hU hUn =>
        ((positiveSlacks c (y a) hm hc (hi a)).2 U hUn hU.ne).ne'⟩
  apply (tendsto_channel_mul_amplitude (fun a => slack c (y a)) (slack c y₀)
    (interval_univ m) hJ hp hD hZero hN hEv).congr'
  apply Filter.Eventually.of_forall
  intro a
  have hC : scale c ^ (m - 1) ≠ 0 := pow_ne_zero _ (scale_pos c hm hc).ne'
  dsimp only
  rw [planar_trace_return_eq_tree_amplitude, add_comm 1, add_sub_cancel_right,
    mul_comm (scale c ^ (m - 1)), mul_div_cancel_right₀ _ hC]

end MarkovScattering.WordResidue
