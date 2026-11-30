import MarkovScattering.PlanarTrace
import MarkovScattering.WordTreeFibres

/-! A visible window can select the maximal words encoding any chosen trees.
Two such windows implement the signed word coefficients of nested commutators. -/

namespace MarkovScattering.ColourWindows

open WordChain WordGeometry WordPlanarTrees WordTreeFibres FiniteReturn
noncomputable section
variable {m : ℕ}

def selectedWindow (hm : 0 < m) (S : Finset (Tree m)) : Finset (State m) :=
  insert (root hm) (S.biUnion leavesFor)

def selectedReturn (hm : 0 < m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ I, I.Nonempty → I ≠ Finset.univ → D I ≤ C) (S : Finset (Tree m)) : ℝ :=
  expectedFirstReturn ((wordModel hm D C hp hu).traceKernel (selectedWindow hm S))
    ⟨root hm, Finset.mem_insert_self ..⟩

theorem selectedReturn_eq (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ I, I.Nonempty → I ≠ Finset.univ → D I ≤ C) (hadd : AdditiveOn (lineGraph m) D Finset.univ)
    (S : Finset (Tree m)) (hS : S ⊆ trees Finset.univ) :
    selectedReturn (by omega) D C hp hu S = 1 + C ^ (m-1) * ∑ T ∈ S, diagramWeight D T := by
  have hm' : 0 < m := by omega
  have hn : root hm' ∉ S.biUnion leavesFor := by
    intro h
    obtain ⟨T, _, hT⟩ := Finset.mem_biUnion.mp h
    exact root_not_leaf hm' hm ((mem_leaves _).mp (leavesFor_subset T hT))
  have h := (wordModel hm' D C hp hu).trace_expectedFirstReturn (selectedWindow hm' S) (Finset.mem_insert_self ..)
  simpa only [wordModel, selectedReturn, selectedWindow, Finset.sum_insert hn, mass_root, div_one,
    sum_selected_leaf_mass D C hm' S hS hadd (fun I hI hi => (hp.2 I hi hI.ne).ne')] using h

/-- Positive orientation, negative orientation, or absent from the observation. -/
def signValue : Option Bool → ℝ
  | some true => 1
  | some false => -1
  | none => 0

def signedTreeReturn (hm : 0 < m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ I, I.Nonempty → I ≠ Finset.univ → D I ≤ C) (sign : Tree m → Option Bool) : ℝ :=
  selectedReturn hm D C hp hu ((trees Finset.univ).filter fun T => sign T = some true) -
    selectedReturn hm D C hp hu ((trees Finset.univ).filter fun T => sign T = some false)

theorem signedTreeReturn_eq (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ I, I.Nonempty → I ≠ Finset.univ → D I ≤ C) (hadd : AdditiveOn (lineGraph m) D Finset.univ)
    (sign : Tree m → Option Bool) :
    signedTreeReturn (by omega) D C hp hu sign =
      C ^ (m-1) * ∑ T ∈ trees Finset.univ, signValue (sign T) * diagramWeight D T := by
  unfold signedTreeReturn
  rw [selectedReturn_eq hm D C hp hu hadd _ (Finset.filter_subset ..),
    selectedReturn_eq hm D C hp hu hadd _ (Finset.filter_subset ..)]
  rw [add_sub_add_left_eq_sub, ← mul_sub, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  rcases h : sign T with _ | (_ | _) <;> simp [signValue]

private def both (a b : Option Bool) : Option Bool := do
  let x ← a
  let y ← b
  return x == y

private theorem signValue_both (a b : Option Bool) : signValue (both a b) = signValue a * signValue b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> norm_num [signValue, both]

private theorem signValue_flip (a : Option Bool) : signValue (a.map (!·)) = -signValue a := by
  rcases a with _ | (_ | _) <;> norm_num [signValue]

/-- The second cyclic order is cut at the external root. At a junction the
first letter decides which child can come first, since their leg labels are disjoint. -/
def wordSign : Tree m → ℕ → List ℕ → Option Bool
  | .tip, start, w => if w = [start] then some true else none
  | .node _ _ _, _, [] => none
  | .node _ l r, start, h :: t =>
    let w := h :: t
    let cut := start + l.tips
    if h < cut then both (wordSign l start (w.take l.tips)) (wordSign r cut (w.drop l.tips))
    else (both (wordSign r cut (w.take r.tips)) (wordSign l start (w.drop r.tips))).map (!·)

/-- Literal coefficient of an external-leg word in the tree bracket, evaluated
by the product rule for homogeneous words. The commutator gives the difference
of the two possible child orders. Each tip is one distinct external-leg letter. -/
def bracketCoefficient : Tree m → ℕ → List ℕ → ℝ
  | .tip, start, w => if w = [start] then 1 else 0
  | .node _ l r, start, w =>
    bracketCoefficient l start (w.take l.tips) * bracketCoefficient r (start+l.tips) (w.drop l.tips) -
    bracketCoefficient r (start+l.tips) (w.take r.tips) * bracketCoefficient l start (w.drop r.tips)

private theorem tips_pos (t : Tree m) : 0 < t.tips := by
  induction t <;> simp_all [Tree.tips]

private theorem sign_nil (t : Tree m) (s) : wordSign t s [] = none := by
  cases t <;> simp [wordSign]

private theorem sign_wrong_head (t : Tree m) (s a : ℕ) (w : List ℕ) (ha : a < s ∨ s+t.tips ≤ a) :
    wordSign t s (a :: w) = none := by
  induction t generalizing s a w with
  | tip =>
    simp only [Tree.tips] at ha
    have hn : a ≠ s := by omega
    simp [wordSign, hn]
  | node i l r ihl ihr =>
    simp only [Tree.tips] at ha
    rw [wordSign]
    split
    next h =>
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (tips_pos l).ne'
      simp only [hk, List.take_succ_cons]
      rw [ihl _ _ _ (by omega)]
      rfl
    next h =>
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (tips_pos r).ne'
      simp only [hk, List.take_succ_cons]
      rw [ihr _ _ _ (by omega)]
      rfl

private theorem sign_take_wrong (t : Tree m) (s a) (w : List ℕ) (ha : a < s ∨ s+t.tips ≤ a) :
    wordSign t s ((a :: w).take t.tips) = none := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (tips_pos t).ne'
  rw [hk, List.take_succ_cons]
  exact sign_wrong_head _ _ _ _ ha

/-- Actual bracket coefficients are always 0, 1 or −1, and the window selector
computes them for every external word. -/
theorem signValue_wordSign (T : Tree m) (start : ℕ) (w : List ℕ) :
    signValue (wordSign T start w) = bracketCoefficient T start w := by
  induction T generalizing start w with
  | tip =>
    simp only [wordSign, bracketCoefficient]
    split <;> rfl
  | node i l r ihl ihr =>
    cases w with
    | nil => simp [wordSign, bracketCoefficient, ← ihl, ← ihr, sign_nil, signValue]
    | cons a w =>
      rw [wordSign, bracketCoefficient]
      simp only [← ihl, ← ihr]
      split
      next h => rw [signValue_both, sign_take_wrong r _ a w (Or.inl h)]; simp [signValue]
      next h => rw [signValue_flip, signValue_both, sign_take_wrong l _ a w (Or.inr (by omega))]; simp [signValue]

/-- Signed double-ordering planar sum in the rooted commutator convention.
The same word kernel serves all choices of the second ordering. -/
theorem doubleOrdering_trace (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ I, I.Nonempty → I ≠ Finset.univ → D I ≤ C) (hadd : AdditiveOn (lineGraph m) D Finset.univ)
    (w : List ℕ) :
    signedTreeReturn (by omega) D C hp hu (fun T => wordSign T 0 w) =
      C ^ (m-1) * ∑ T ∈ trees Finset.univ, bracketCoefficient T 0 w * diagramWeight D T := by
  rw [signedTreeReturn_eq hm D C hp hu hadd]
  simp only [signValue_wordSign]

end
end MarkovScattering.ColourWindows
