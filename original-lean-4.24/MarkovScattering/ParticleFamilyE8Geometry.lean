import MarkovScattering.ParticleFamilyE8Actions

/-! Geometric recognition of the two gauge classes of the E8 restriction. -/

namespace MarkovScattering.ParticleFamily.E8

open E8Data

/-- The selected basis has Cartan type E6 × A2, with zero mixed pairings. -/
theorem subsystem_cartan : ∀ (i j : Generator),
    pairing (subsystemSimple i) (subsystemSimple j) =
      if i = j then 2 else if
        ((i.val < 6 ∧ j.val < 6) ∧ ((i,j) ∈ bonds ∨ (j,i) ∈ bonds)) ∨
        (6 ≤ i.val ∧ 6 ≤ j.val) then -1 else 0 := by
  decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
/-- The 72-state class consists exactly of the E8 roots in the span of the
six E6 simple roots. -/
theorem e6_gauge_component (x : Root) :
    component x = 1 ↔ root x 6 = 0 ∧ root x 7 = 0 := by
  have h : (List.finRange 240).all (fun x => decide
    (component x = 1 ↔ root x 6 = 0 ∧ root x 7 = 0)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) x (by simp))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
/-- The six-state class consists exactly of the E8 roots orthogonal to E6. -/
theorem a2_gauge_component (x : Root) :
    component x = 0 ↔ ∀ i : Fin 6, pairing (root x) (simple (Fin.castLE (by decide) i)) = 0 := by
  have h : (List.finRange 240).all (fun x => decide (component x = 0 ↔
    ∀ i : Fin 6, pairing (root x) (simple (Fin.castLE (by decide) i)) = 0)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) x (by simp))

end MarkovScattering.ParticleFamily.E8
