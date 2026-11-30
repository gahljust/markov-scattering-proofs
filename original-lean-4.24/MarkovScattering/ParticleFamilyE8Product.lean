import MarkovScattering.ParticleFamilyE8

/-! Each of the two 81-root classes is the product of a 27-element
E6 pairing set and a three-element A2 pairing set. -/

namespace MarkovScattering.ParticleFamily.E8

open E8Data

/-- The two conjugate 81-root sectors. -/
def matterClass (hand : Bool) : Fin 4 := if hand then 3 else 2

abbrev MatterSector (hand : Bool) := {x : Root // component x = matterClass hand}

def matterIndex (hand : Bool) (x : Root) : Fin 27 :=
  Fin.ofNat 27 ((if hand then matterLabel3 else matterLabel2) x.val)

def familyIndex (hand : Bool) (x : Root) : Fin 3 :=
  Fin.ofNat 3 ((if hand then familyLabel3 else familyLabel2) x.val)

def productRoot (hand : Bool) (p : Fin 27 × Fin 3) : Root :=
  Fin.ofNat 240 ((if hand then productRoot3 else productRoot2) (3*p.1.val+p.2.val))

def matterPairingVector (hand : Bool) (u : Fin 27) (i : Fin 6) : ℤ :=
  (((if hand then matterPairing3 else matterPairing2) (6*u.val+i.val) : ℕ) : ℤ) - 3

def familyPairingVector (hand : Bool) (u : Fin 3) (i : Fin 2) : ℤ :=
  (((if hand then familyPairing3 else familyPairing2) (2*u.val+i.val) : ℕ) : ℤ) - 3

private theorem all_roots (P : Root → Bool) (h : (List.finRange 240).all P = true) (x : Root) :
    P x = true := (List.all_eq_true.mp h) x (by simp)

private theorem all_hands {p : Bool → Prop} (hfalse : p false) (htrue : p true) (b : Bool) : p b := by
  cases b
  · exact hfalse
  · exact htrue

private def checkLeft (hand : Bool) (x : Root) : Bool :=
  decide (component x = matterClass hand →
    productRoot hand (matterIndex hand x, familyIndex hand x) = x)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private theorem product_left (hand : Bool) (x : Root) (h : component x = matterClass hand) :
    productRoot hand (matterIndex hand x, familyIndex hand x) = x := by
  have hall := all_hands (p := fun b => (List.finRange 240).all (checkLeft b) = true)
    (by decide) (by decide) hand
  exact (of_decide_eq_true (all_roots _ hall x)) h

private def checkRight (hand : Bool) (u : Fin 27) (v : Fin 3) : Bool :=
  let x := productRoot hand (u,v)
  decide (component x = matterClass hand ∧ matterIndex hand x = u ∧ familyIndex hand x = v)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private theorem product_right (hand : Bool) (u : Fin 27) (v : Fin 3) :
    component (productRoot hand (u,v)) = matterClass hand ∧
      matterIndex hand (productRoot hand (u,v)) = u ∧ familyIndex hand (productRoot hand (u,v)) = v := by
  let P := fun b => (List.finRange 27).all
    (fun a => (List.finRange 3).all (checkRight b a)) = true
  have hall := all_hands (p := P) (by decide) (by decide) hand
  have h₁ := (List.all_eq_true.mp hall) u (by simp)
  exact of_decide_eq_true ((List.all_eq_true.mp h₁) v (by simp))

/-- A bijection between the root sector and its two physical pairing labels. -/
def matterProduct (hand : Bool) : MatterSector hand ≃ Fin 27 × Fin 3 where
  toFun x := (matterIndex hand x, familyIndex hand x)
  invFun p := ⟨productRoot hand p, (product_right hand p.1 p.2).1⟩
  left_inv x := Subtype.ext (product_left hand x x.2)
  right_inv p := Prod.ext (product_right hand p.1 p.2).2.1 (product_right hand p.1 p.2).2.2

private def checkPairing (hand : Bool) (x : Root) : Bool :=
  !(component x == matterClass hand) ||
    ((List.finRange 6).all (fun i => matterPairingVector hand (matterIndex hand x) i ==
      pairing (root x) (simple (Fin.castLE (by decide) i)))) &&
    ((List.finRange 2).all (fun i => familyPairingVector hand (familyIndex hand x) i ==
      pairing (root x) (familySimpleRows i)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private theorem check_matter_pairings (hand : Bool) (x : MatterSector hand) :
    (∀ i : Fin 6, matterPairingVector hand (matterProduct hand x).1 i =
      pairing (root x) (simple (Fin.castLE (by decide) i))) ∧
    (∀ i : Fin 2, familyPairingVector hand (matterProduct hand x).2 i =
      pairing (root x) (familySimpleRows i)) := by
  have hall := all_hands (p := fun b => (List.finRange 240).all (checkPairing b) = true)
    (by decide) (by decide) hand
  have h := all_roots _ hall x.1
  have hx : (component x.1 == matterClass hand) = true := by simp [x.2]
  simp only [checkPairing, hx, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact ⟨fun i => of_decide_eq_true ((List.all_eq_true.mp h.1) i (by simp)),
    fun i => of_decide_eq_true ((List.all_eq_true.mp h.2) i (by simp))⟩

theorem matter_pairing (hand : Bool) (x : MatterSector hand) (i : Fin 6) :
    matterPairingVector hand (matterProduct hand x).1 i =
      pairing (root x) (simple (Fin.castLE (by decide) i)) :=
  (check_matter_pairings hand x).1 i

theorem family_pairing (hand : Bool) (x : MatterSector hand) (i : Fin 2) :
    familyPairingVector hand (matterProduct hand x).2 i =
      pairing (root x) (familySimpleRows i) :=
  (check_matter_pairings hand x).2 i

end MarkovScattering.ParticleFamily.E8
