import MarkovScattering.ParticleFamilyE8Product
import MarkovScattering.ParticleFamilyE8Roots

/-! The two family classes are exchanged by negation. The matter and family
generators act on separate coordinates of each 27-by-3 sector. -/

namespace MarkovScattering.ParticleFamily.E8

def opposite (x : Root) : Root := ⟨239-x.val, by omega⟩

private theorem all_roots (P : Root → Bool) (h : (List.finRange 240).all P = true) (x : Root) :
    P x = true := (List.all_eq_true.mp h) x (by simp)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem opposite_coordinates (x : Root) : root (opposite x) = fun j => -root x j := by
  funext j
  have h : (List.finRange 240).all (fun x => (List.finRange 8).all
    (fun j => decide (root (opposite x) j = -root x j))) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp (all_roots _ h x)) j (by simp))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem opposite_swaps_matter (hand : Bool) (x : MatterSector hand) :
    component (opposite x) = matterClass (!hand) := by
  have h (b : Bool) : (List.finRange 240).all (fun x => decide
      (component x = matterClass b → component (opposite x) = matterClass (!b))) = true := by
    cases b <;> decide
  exact (of_decide_eq_true (all_roots _ (h hand) x)) x.2

def sectorAction (hand : Bool) (i : Generator) (x : MatterSector hand) : MatterSector hand :=
  ⟨subsystemAction i x, (subsystem_preserves i x).trans x.2⟩

/-- Apply an E6 generator in a fixed family. The resulting matter label is
the same for every family. -/
def matterAction (hand : Bool) (i : Generator) (u : Fin 27) : Fin 27 :=
  matterIndex hand (subsystemAction i (productRoot hand (u,0)))

/-- Apply an A2 generator at a fixed matter weight. The resulting family
label is the same for every matter weight. -/
def familyAction (hand : Bool) (i : Generator) (v : Fin 3) : Fin 3 :=
  familyIndex hand (subsystemAction i (productRoot hand (0,v)))

private def checkAction (hand : Bool) (x : Root) (i : Generator) : Bool :=
  decide (component x = matterClass hand →
    (matterIndex hand (subsystemAction i x), familyIndex hand (subsystemAction i x)) =
      if i.val < 6 then (matterAction hand i (matterIndex hand x), familyIndex hand x)
      else (matterIndex hand x, familyAction hand i (familyIndex hand x)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem product_action (hand : Bool) (x : MatterSector hand) (i : Generator) :
    matterProduct hand (sectorAction hand i x) =
      if i.val < 6 then (matterAction hand i (matterProduct hand x).1, (matterProduct hand x).2)
      else ((matterProduct hand x).1, familyAction hand i (matterProduct hand x).2) := by
  have h (b : Bool) : (List.finRange 240).all (fun x => (List.finRange 8).all (checkAction b x)) =
      true := by cases b <;> decide
  exact (of_decide_eq_true ((List.all_eq_true.mp (all_roots _ (h hand) x)) i (by simp))) x.2

/-- The two A2 simple reflections are the two adjacent transpositions in
some ordering of the three family weights, and each has exactly one fixed weight. -/
theorem family_two_generators :
    ∀ b : Bool, (∃ u v w : Fin 3, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      familyAction b 6 u = v ∧ familyAction b 6 v = u ∧ familyAction b 6 w = w ∧
      familyAction b 7 u = u ∧ familyAction b 7 v = w ∧ familyAction b 7 w = v) := by
  decide

end MarkovScattering.ParticleFamily.E8
