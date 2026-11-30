import MarkovScattering.SpeciesTreeMarkov
import Mathlib.Data.Fintype.Pi

/-! Ordered trees with a finite set of allowed incoming valences. Vertices
with three or more children are genuine contact interactions with one
tensor and no internal edges between those children. -/

namespace MarkovScattering.SpeciesTree.Contact

open GraphMomentum

noncomputable section

/-- The index k selects an incoming arity k+2, hence total valence k+3.
A leaf label describes a local external preparation. -/
inductive Shape (p : ℕ) (L J : Type*)
  | leaf (label : L)
  | node (k : Fin p) (label : J) (children : Fin (k.val+2) → Shape p L J)

variable {p : ℕ} {L J A : Type*}

def Shape.word : Shape p L J → List L
  | .leaf l => [l]
  | .node _ _ children => (List.ofFn fun i => (children i).word).flatten

def Shape.leafCount : Shape p L J → ℕ
  | .leaf _ => 1
  | .node _ _ children => ∑ i, (children i).leafCount

theorem Shape.leafCount_eq_word_length (T : Shape p L J) : T.leafCount = T.word.length := by
  induction T with
  | leaf => rfl
  | node k j c ih =>
    simp only [Shape.leafCount,Shape.word,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,ih]

def Shape.Fits : ℕ → Shape p L J → Prop
  | _, .leaf _ => True
  | 0, .node _ _ _ => False
  | h+1, .node _ _ children => ∀ i, Shape.Fits h (children i)

theorem Shape.fits_mono {T : Shape p L J} {a b : ℕ} (h : a ≤ b) (ha : T.Fits a) : T.Fits b := by
  induction T generalizing a b with
  | leaf l => cases b <;> trivial
  | node k j c ih =>
    cases a with
    | zero => exact ha.elim
    | succ a =>
      cases b with
      | zero => omega
      | succ b => exact fun i => ih i (Nat.le_of_succ_le_succ h) (ha i)

theorem Shape.leafCount_pos (T : Shape p L J) : 0 < T.leafCount := by
  induction T with
  | leaf => exact Nat.zero_lt_one
  | node k j c ih =>
    change 0 < ∑ i, (c i).leafCount
    exact (ih 0).trans_le (Finset.single_le_sum (f := fun t => (c t).leafCount)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))

private theorem child_leafCount_lt (k : Fin p) (c : Fin (k.val+2) → Shape p L J) (i : Fin (k.val+2)) :
    (c i).leafCount < ∑ j, (c j).leafCount := by
  classical
  let one : Fin (k.val+2) := ⟨1, by omega⟩
  let j : Fin (k.val+2) := if i = 0 then one else 0
  have h : j ≠ i := by
    intro he
    by_cases hi : i = 0
    · have hj : one ≠ 0 := by
        intro eq
        have hh := congrArg Fin.val eq
        change 1 = 0 at hh
        omega
      exact hj (by simpa [j,hi] using he)
    · simp [j,hi] at he
      exact hi he.symm
  have hp : 0 < ∑ t ∈ (Finset.univ : Finset (Fin (k.val+2))).erase i, (c t).leafCount :=
    (c j).leafCount_pos.trans_le (Finset.single_le_sum (f := fun t => (c t).leafCount)
    (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩))
  calc
    (c i).leafCount < (∑ t ∈ Finset.univ.erase i, (c t).leafCount) + (c i).leafCount :=
      Nat.lt_add_of_pos_left hp
    _ = _ := Finset.sum_erase_add _ _ (Finset.mem_univ i)

theorem Shape.fits_leafCount (T : Shape p L J) : T.Fits T.leafCount := by
  induction T with
  | leaf => trivial
  | node k j c ih =>
    have hp : 0 < (Shape.node k j c).leafCount := (Shape.node k j c).leafCount_pos
    rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨a,ha⟩
    rw [ha]
    intro i
    exact Shape.fits_mono (Nat.le_of_lt_succ (ha ▸ child_leafCount_lt k c i)) (ih i)

section Enumeration
variable [Fintype L] [Fintype J]

def treesUpTo (h : ℕ) : Finset (Shape p L J) := by
  classical
  induction h with
  | zero => exact Finset.univ.image Shape.leaf
  | succ _ previous =>
    exact Finset.univ.image Shape.leaf ∪
      Finset.univ.biUnion (fun k : Fin p => Finset.univ.biUnion (fun j : J =>
        (Fintype.piFinset (fun _ : Fin (k.val+2) => previous)).image (Shape.node k j)))

theorem mem_treesUpTo (h : ℕ) (T : Shape p L J) : T ∈ treesUpTo h ↔ T.Fits h := by
  classical
  induction h generalizing T with
  | zero => cases T <;> simp [treesUpTo,Shape.Fits]
  | succ h ih =>
    cases T with
    | leaf l => simp [treesUpTo,Shape.Fits]
    | node k j c =>
      simp only [treesUpTo,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,
        Shape.Fits,Finset.mem_biUnion, Fintype.mem_piFinset]
      constructor
      · rintro (⟨_,he⟩ | ⟨a,b,u,hu,he⟩)
        · cases he
        · cases he
          exact fun i => (ih (c i)).1 (hu i)
      · intro hw
        exact Or.inr ⟨k,j,c,
          fun i => (ih (c i)).2 (hw i),rfl⟩

/-- Every shape with the prescribed ordered word appears exactly once.
There is no multiplicity-dependent upper bound on the word length. -/
def trees (w : List L) : Finset (Shape p L J) := by
  classical
  exact (treesUpTo w.length).filter (fun T => T.word = w)

theorem mem_trees (w : List L) (T : Shape p L J) : T ∈ trees w ↔ T.word = w := by
  classical
  simp only [trees,Finset.mem_filter,mem_treesUpTo,and_iff_right_iff_imp]
  intro h
  rw [← h,← T.leafCount_eq_word_length]
  exact T.fits_leafCount

end Enumeration

/-- Every vertex tensor receives the output index and all ordered incoming
indices. A channel is specified by its ordered word of external labels. -/
structure LocalData (p : ℕ) (L J A : Type*) where
  external : L → A → ℂ
  vertex : ∀ k : Fin p, J → (Fin (k.val+2) → List L) → A → (Fin (k.val+2) → A) → ℂ
  propagator : List L → A → A → ℂ

variable [Fintype A] [DecidableEq A]

def connection (d : LocalData p L J A) : Shape p L J → A → A → ℂ
  | .leaf _, a, b => if a = b then 1 else 0
  | .node k j c, a, b => d.propagator (Shape.node k j c).word a b

/-- The common amputated current. There is one tensor at each contact,
and only a connection to each child. -/
def current (d : LocalData p L J A) : Shape p L J → A → ℂ
  | .leaf l, a => d.external l a
  | .node k j c, a => ∑ q : Fin (k.val+2) → A,
    d.vertex k j (fun i => (c i).word) a q *
      ∏ i, ∑ b, connection d (c i) (q i) b * current d (c i) b

def treeSum [Fintype L] [Fintype J] (d : LocalData p L J A) (w : List L) (a : A) : ℂ :=
  ∑ T ∈ trees w, current d T a

end
end MarkovScattering.SpeciesTree.Contact
