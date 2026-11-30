import MarkovScattering.SpeciesTreeMarkov
import MarkovScattering.PlanarTrace

/-! The original scalar planar formula is the one-species specialization. -/

namespace MarkovScattering.SpeciesTree
open WordPlanarTrees WordGeometry
noncomputable section

variable {m : ℕ}

def scalarData (D : Finset (Fin m) → ℂ) : LocalData m Unit where
  external := fun _ _ => 1
  vertex := fun _ _ _ _ _ _ => 1
  propagator := fun S _ _ => (D S)⁻¹

theorem scalar_diagram_and_branch (D : Finset (Fin m) → ℂ) (T : Tree m) (i : ℕ) :
    diagramCurrent (scalarData D) T i () = diagramWeight D T ∧
      branchCurrent (scalarData D) T i () = branchWeight D T := by
  induction T generalizing i with
  | tip => simp [diagramCurrent,diagramWeight,branchCurrent_tip,branchWeight,scalarData]
  | node j L R ihL ihR =>
    have h : diagramCurrent (scalarData D) (.node j L R) i () =
        diagramWeight D (.node j L R) := by
      simp only [diagramCurrent_node,Fintype.sum_unique]
      change 1 * branchCurrent (scalarData D) L i () * branchCurrent (scalarData D) R (i+L.tips) () = _
      rw [(ihL i).2,(ihR (i+L.tips)).2,one_mul,diagramWeight]
    refine ⟨h,?_⟩
    simp only [branchCurrent_node,Fintype.sum_unique]
    change _ * diagramCurrent (scalarData D) (.node j L R) i () = _
    rw [h]
    simp only [scalarData,diagramWeight,branchWeight,mul_assoc]

theorem scalar_observe_eq_planar (D : Finset (Fin m) → ℂ) (S : Finset (Fin m)) (i : ℕ) :
    observe (scalarData D) S i () = amplitude D S := by
  rw [observe_eq_treeSum,treeSum,amplitude]
  exact Finset.sum_congr rfl (fun T _ => (scalar_diagram_and_branch D T i).1)

theorem scalar_observe_eq_rootOrderSum (D : Finset (Fin m) → ℂ) (S : Finset (Fin m))
    (hi : Interval S) (hadd : AdditiveOn (lineGraph m) D S)
    (hnz : ∀ ⦃T : Finset (Fin m)⦄, T ⊂ S → T.Nonempty → D T ≠ 0) (i : ℕ) :
    observe (scalarData D) S i () = rootOrderSum D S :=
  (scalar_observe_eq_planar D S i).trans (rootOrderSum_eq_amplitude D S hi hadd hnz).symm

private theorem scalar_branch_cast (D : Finset (Fin m) → ℝ) (T : Tree m) :
    branchWeight (fun S => (D S : ℂ)) T = ((branchWeight D T : ℝ) : ℂ) := by
  induction T with
  | tip => simp [branchWeight]
  | node j L R ihL ihR => simp [branchWeight,ihL,ihR]

theorem scalar_amplitude_cast (D : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    amplitude (fun S => (D S : ℂ)) S = ((amplitude D S : ℝ) : ℂ) := by
  rw [amplitude,amplitude,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro T _
  cases T <;> simp [diagramWeight,scalar_branch_cast]

/-- The scalar word-chain first-return law reads the same normalized tree
amplitude as the phase transfer for one species. -/
theorem scalar_observe_eq_normalized_return (hm : 2 ≤ m)
    (c : Finset (Fin m) → ℝ) (y : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I) (hy : ∑ a, y a = scale c)
    (hi : InInterior c y) (i : ℕ) :
    observe (scalarData (fun S => ((slack c y S : ℝ) : ℂ))) Finset.univ i () =
      (((planarReturn hm c y hc hy hi - 1) / scale c ^ (m-1) : ℝ) : ℂ) := by
  rw [scalar_observe_eq_planar,scalar_amplitude_cast,planar_trace_return_eq_tree_amplitude]
  congr 1
  have hs := pow_ne_zero (m-1) (scale_pos c hm hc).ne'
  rw [add_comm (1 : ℝ),add_sub_cancel_right,mul_comm,mul_div_cancel_right₀ _ hs]

end
end MarkovScattering.SpeciesTree
