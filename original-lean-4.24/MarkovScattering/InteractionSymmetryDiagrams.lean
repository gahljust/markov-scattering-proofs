import MarkovScattering.InteractionSymmetrySites
import MarkovScattering.SpeciesTreeScalar
import MarkovScattering.WordResidue
import Mathlib.Analysis.Complex.Basic

/-! The same three-site interaction is evaluated by the actual ordered
species-tree compiler at every multiplicity. -/

namespace MarkovScattering.InteractionSymmetry

open SpeciesTree WordPlanarTrees WordGeometry WordResidue
open scoped BigOperators
noncomputable section

variable {m : ℕ}

/-- Pointwise multiplication on the physical sites supplies the cubic
vertex. The scalar propagator is shared by all three species. -/
def siteData (D : Finset (Fin m) → ℂ) (v : Fin 3 → ℂ) : LocalData m (Fin 3) where
  external := fun _ a => v a
  vertex := fun _ _ _ a b c => if b = a then if c = a then 1 else 0 else 0
  propagator := fun S a b => if b = a then (D S)⁻¹ else 0

/-- Site species never mix. Relative to the scalar tree, the only factor in
each current is the corresponding site amplitude at every leaf. -/
theorem site_diagram_and_branch (D : Finset (Fin m) → ℂ) (v : Fin 3 → ℂ)
    (T : Tree m) (i : ℕ) (a : Fin 3) :
    diagramCurrent (siteData D v) T i a = (v a)^T.tips * diagramWeight D T ∧
      branchCurrent (siteData D v) T i a = (v a)^T.tips * branchWeight D T := by
  induction T generalizing i with
  | tip => simp [diagramCurrent, diagramWeight, branchCurrent_tip, branchWeight, siteData, Tree.tips]
  | node j L R ihL ihR =>
    have he : diagramCurrent (siteData D v) (.node j L R) i a =
        branchCurrent (siteData D v) L i a * branchCurrent (siteData D v) R (i+L.tips) a := by
      rw [diagramCurrent_node]
      simp [siteData, ite_mul]
    have h : diagramCurrent (siteData D v) (.node j L R) i a =
        (v a)^(.node j L R : Tree m).tips * diagramWeight D (.node j L R) := by
      rw [he, (ihL i).2, (ihR (i+L.tips)).2]
      simp only [Tree.tips, pow_add, diagramWeight]
      ring
    refine ⟨h,?_⟩
    rw [branchCurrent_node]
    simp only [siteData, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change _ * diagramCurrent (siteData D v) (.node j L R) i a = _
    rw [h, diagramWeight, branchWeight]
    ring

/-- All planar trees have the same external site factor at fixed multiplicity,
including with kinematics-dependent propagators. -/
theorem site_observe_eq_amplitude (D : Finset (Fin m) → ℂ) (v : Fin 3 → ℂ)
    (S : Finset (Fin m)) (i : ℕ) (a : Fin 3) :
    observe (siteData D v) S i a = (v a)^(S.card+1) * amplitude D S := by
  rw [observe_eq_treeSum, treeSum, amplitude, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [(site_diagram_and_branch D v T i a).1, T.tips_eq, ((mem_trees T S).mp hT).junctions]

def singletObservation (D : Finset (Fin m) → ℂ) (x : Doublet) (i : ℕ) : ℂ :=
  ∑ a : Fin 3, observe (siteData D (fun a => (siteCoordinates x a : ℂ))) Finset.univ i a

/-- The external polarization e₁ has exactly the weights 1, 1, -2 at the three
sites. The unnormalized singlet readout is nonzero at every tree multiplicity
where the scalar planar amplitude is nonzero. -/
theorem singletObservation_e₁ (D : Finset (Fin m) → ℂ) (i : ℕ) :
    singletObservation D e₁ i =
      (2 + (-2 : ℂ)^(m+1)) * amplitude D Finset.univ := by
  unfold singletObservation
  simp_rw [site_observe_eq_amplitude]
  rw [← Finset.sum_mul, Fin.sum_univ_three]
  have h₀ : ((siteCoordinates e₁ 0 : ℝ) : ℂ) = 1 := by norm_num [siteCoordinates,e₁]
  have h₁ : ((siteCoordinates e₁ 1 : ℝ) : ℂ) = 1 := by norm_num [siteCoordinates,e₁]
  have h₂ : ((siteCoordinates e₁ 2 : ℝ) : ℂ) = -2 := by
    change ((siteCoordinates e₁ (⟨2, by decide⟩ : Fin 3) : ℝ) : ℂ) = _
    norm_num [siteCoordinates,e₁]
  rw [h₀,h₁,h₂]
  norm_num

private theorem polarization_factor_ne (hm : 0 < m) : 2 + (-2 : ℂ)^(m+1) ≠ 0 := by
  intro h
  have he : (-2 : ℂ)^(m+1) = -2 := by linear_combination h
  have hnorm := congrArg norm he
  have hh : (2:ℝ)^(m+1) = 2 := by
    simpa [norm_pow] using hnorm
  have hle : (2:ℝ)^2 ≤ (2:ℝ)^(m+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hh] at hle
  norm_num at hle

theorem singletObservation_e₁_ne_zero (hm : 0 < m) (D : Finset (Fin m) → ℂ)
    (hD : amplitude D Finset.univ ≠ 0) (i : ℕ) :
    singletObservation D e₁ i ≠ 0 := by
  rw [singletObservation_e₁]
  exact mul_ne_zero (polarization_factor_ne hm) hD

/-- On the physical positive slice the scalar factor is the normalized
actual return of the word chain and the nonabelian factor is explicit. -/
theorem singletObservation_eq_word_return (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (y : Fin m → ℝ) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hy : ∑ a, y a = scale c) (hi : InInterior c y) (i : ℕ) :
    singletObservation (fun S => ((slack c y S : ℝ) : ℂ)) e₁ i =
      (2 + (-2 : ℂ)^(m+1)) *
        (((planarReturn hm c y hc hy hi - 1) / scale c ^ (m-1) : ℝ) : ℂ) := by
  rw [singletObservation_e₁, ← scalar_observe_eq_planar _ _ i,
    scalar_observe_eq_normalized_return hm c y hc hy hi]

private theorem positive_list_product (l : List ℝ) (h : ∀ a ∈ l, 0 < a) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact mul_pos (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem positive_planar_amplitude (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (y : Fin m → ℝ) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hi : InInterior c y) : 0 < amplitude (slack c y) Finset.univ := by
  have hs := positiveSlacks c y hm hc hi
  rw [← rootOrderSum_eq_amplitude _ _ (interval_univ m) (slack_additive c y)
    (fun T hT hN => (hs.2 T hN hT.ne).ne')]
  unfold rootOrderSum
  apply Finset.sum_pos
  · intro l hl
    rw [orderWeight_eq_prod]
    apply positive_list_product
    intro a ha
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hN,hP⟩ := prefixSets_tail_proper hl hA
    exact inv_pos.mpr (hs.2 A hN hP.ne)
  · exact ⟨Finset.univ.toList, (mem_orders _ _).mpr
      ⟨Finset.univ.nodup_toList, Finset.univ.toList_toFinset⟩⟩

/-- Every admissible multiplicity and every physical positive point gives a
nonzero all-doublet-to-singlet amplitude in this nonabelian benchmark. -/
theorem singletObservation_physical_ne_zero (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ)
    (y : Fin m → ℝ) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hy : ∑ a, y a = scale c) (hi : InInterior c y) (i : ℕ) :
    singletObservation (fun S => ((slack c y S : ℝ) : ℂ)) e₁ i ≠ 0 := by
  rw [singletObservation_eq_word_return hm c y hc hy hi]
  apply mul_ne_zero (polarization_factor_ne (by omega))
  have he : ((planarReturn hm c y hc hy hi - 1) / scale c ^ (m-1)) =
      amplitude (slack c y) Finset.univ := by
    rw [planar_trace_return_eq_tree_amplitude, add_comm 1, add_sub_cancel_right,
      mul_comm (scale c ^ (m-1)), mul_div_cancel_right₀ _ (pow_ne_zero _ (scale_pos c hm hc).ne')]
  rw [he]
  exact_mod_cast (positive_planar_amplitude hm c y hc hi).ne'

end
end MarkovScattering.InteractionSymmetry
