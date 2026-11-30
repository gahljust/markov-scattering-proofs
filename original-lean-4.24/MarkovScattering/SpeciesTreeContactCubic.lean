import MarkovScattering.SpeciesTreeContact

/-! The native contact constructor specializes to the cubic current on every
ordered binary shape. A leaf word carries its positional preparation and
the gap following each leaf. -/

namespace MarkovScattering.SpeciesTree

open WordPlanarTrees
noncomputable section

variable {m : ℕ}

abbrev MarkedLeaf (m : ℕ) := ℕ × Option (Fin m)

private def pairInputs {X : Type*} (a b : X) : Fin 2 → X :=
  Fin.cons a (fun _ => b)

/-- An incoming gap marker belongs to the rightmost leaf. A split places
its own gap after the last leaf of its left child. -/
def embedCubic : Tree m → ℕ → Option (Fin m) → Contact.Shape 1 (MarkedLeaf m) (Fin m)
  | .tip, i, b => .leaf (i,b)
  | .node j L R, i, b => .node 0 j
    (pairInputs (embedCubic L i (some j)) (embedCubic R (i+L.tips) b))

private def lastOffset : Tree m → ℕ → ℕ
  | .tip, i => i
  | .node _ L R, i => lastOffset R (i+L.tips)

private def prefixLeaves : Tree m → ℕ → List (MarkedLeaf m)
  | .tip, _ => []
  | .node j L R, i =>
    prefixLeaves L i ++ [(lastOffset L i,some j)] ++ prefixLeaves R (i+L.tips)

private theorem embedCubic_word (T : Tree m) (i : ℕ) (b : Option (Fin m)) :
    (embedCubic T i b).word = prefixLeaves T i ++ [(lastOffset T i,b)] := by
  induction T generalizing i b with
  | tip => rfl
  | node j L R ihL ihR =>
    simp [embedCubic,Contact.Shape.word,List.ofFn_succ,pairInputs,
      ihL,ihR,prefixLeaves,lastOffset,List.append_assoc]

/-- The trailing marker is outside the current. Other marks are precisely
the channels' junction gaps. -/
def recoverGaps (w : List (MarkedLeaf m)) : Finset (Fin m) :=
  (w.dropLast.filterMap Prod.snd).toFinset

private theorem prefixLeaves_gaps (T : Tree m) (i : ℕ) :
    ((prefixLeaves T i).filterMap Prod.snd).toFinset = T.gaps := by
  induction T generalizing i with
  | tip => rfl
  | node j L R ihL ihR =>
    simp [prefixLeaves,Tree.gaps,List.filterMap_append,List.toFinset_append,ihL,ihR]

theorem recoverGaps_embedCubic (T : Tree m) (i : ℕ) (b : Option (Fin m)) :
    recoverGaps (embedCubic T i b).word = T.gaps := by
  rw [recoverGaps,embedCubic_word,List.dropLast_concat,prefixLeaves_gaps]

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Restrict the generic contact tensor to two ordered inputs, decoding the
same gap label and child channels as the binary current. -/
def cubicAsContact (d : LocalData m A) : Contact.LocalData 1 (MarkedLeaf m) (Fin m) A where
  external := fun x => d.external x.1
  vertex := fun k j w a s => by
    letI : Subsingleton (Fin 1) := inferInstance
    have h : k = 0 := Subsingleton.elim _ _
    subst k
    exact d.vertex j (recoverGaps (w 0)) (recoverGaps (w 1)) a (s 0) (s 1)
  propagator := fun w => d.propagator (recoverGaps w)

omit [Fintype A] in
private theorem embedCubic_connection (d : LocalData m A) (T : Tree m) (i : ℕ)
    (b : Option (Fin m)) (a e : A) :
    Contact.connection (cubicAsContact d) (embedCubic T i b) a e = connection d T a e := by
  cases T with
  | tip => simp [embedCubic,Contact.connection]
  | node j L R =>
    simp only [connection_node]
    change d.propagator (recoverGaps (embedCubic (.node j L R) i b).word) a e = _
    rw [recoverGaps_embedCubic]

private def pairEquiv (A : Type*) : A × A ≃ (Fin 2 → A) where
  toFun x := pairInputs x.1 x.2
  invFun q := (q 0,q 1)
  left_inv x := by cases x; rfl
  right_inv q := by
    funext i
    fin_cases i <;> rfl

/-- The cubic model is a genuine specialization of the native contact
constructor, preserving the species currents on each shape exactly. -/
theorem contact_current_embedCubic (d : LocalData m A) (T : Tree m) (i : ℕ)
    (b : Option (Fin m)) (a : A) :
    Contact.current (cubicAsContact d) (embedCubic T i b) a = diagramCurrent d T i a := by
  induction T generalizing i b a with
  | tip => rfl
  | node j L R ihL ihR =>
    simp only [embedCubic,Contact.current]
    let C : Fin 2 → Contact.Shape 1 (MarkedLeaf m) (Fin m) :=
      pairInputs (embedCubic L i (some j)) (embedCubic R (i+L.tips) b)
    change (∑ q : Fin 2 → A,
      (cubicAsContact d).vertex 0 j (fun k => (C k).word) a q *
        ∏ k : Fin 2, ∑ e, Contact.connection (cubicAsContact d) (C k) (q k) e *
          Contact.current (cubicAsContact d) (C k) e) = _
    simp only [Fin.prod_univ_two]
    change (∑ q : Fin 2 → A,
      d.vertex j (recoverGaps (embedCubic L i (some j)).word)
        (recoverGaps (embedCubic R (i+L.tips) b).word) a (q 0) (q 1) *
      ((∑ e, Contact.connection (cubicAsContact d) (embedCubic L i (some j)) (q 0) e *
        Contact.current (cubicAsContact d) (embedCubic L i (some j)) e) *
       ∑ e, Contact.connection (cubicAsContact d) (embedCubic R (i+L.tips) b) (q 1) e *
        Contact.current (cubicAsContact d) (embedCubic R (i+L.tips) b) e)) = _
    simp_rw [recoverGaps_embedCubic,embedCubic_connection,ihL,ihR,← branchCurrent_eq_connection]
    rw [← (pairEquiv A).sum_comp,Fintype.sum_prod_type,diagramCurrent_node]
    simp [pairEquiv,pairInputs,mul_assoc]

end
end MarkovScattering.SpeciesTree
