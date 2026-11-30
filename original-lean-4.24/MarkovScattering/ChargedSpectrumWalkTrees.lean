import MarkovScattering.ChargedSpectrumWalk
import MarkovScattering.SpeciesTreeMarkov

/-! The same finite abelian walk supplies the species and propagator shifts.
A uniformly shared site supplies the cubic interaction at every vertex. -/

namespace MarkovScattering.ChargedSpectrum.Walk
noncomputable section
open WordPlanarTrees

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq (Mode G)] {m : ℕ}

/-- Charge of a consecutive block of external leaves. -/
def block (q : ℕ → Mode G) (i n : ℕ) : Mode G :=
  ∑ t ∈ Finset.range n, q (i+t)

omit [Fintype G] [DecidableEq (Mode G)] in
theorem block_add (q : ℕ → Mode G) (i l r : ℕ) :
    block q i (l+r) = block q i l + block q (i+l) r := by
  simp only [block,Finset.sum_range_add,Nat.add_assoc]

/-- The supplied virtuality is independent of species. The mass is measured
on the same jump law at every internal edge. -/
def localData (offset scale : ℝ) (p : G → ℝ) (q : ℕ → Mode G)
    (X : Finset (Fin m) → ℝ) : SpeciesTree.LocalData m (Mode G) where
  external i a := if a = q i then 1 else 0
  vertex _ _ _ a l r := (∑ x : G, l x * r x * a (-x)) / (Fintype.card G : ℂ)
  propagator S a e := if e = a then ((X S - massSquared offset scale p a : ℝ) : ℂ)⁻¹ else 0

/-- Compute an attached tree using a single routed charge on each cut. -/
def routedBranch (offset scale : ℝ) (p : G → ℝ) (q : ℕ → Mode G)
    (X : Finset (Fin m) → ℝ) : Tree m → ℕ → ℂ
  | .tip, _ => 1
  | .node j L R, i =>
      ((X (WordPlanarTrees.Tree.node j L R).gaps - massSquared offset scale p (block q i (L.tips+R.tips)) : ℝ) : ℂ)⁻¹ *
        routedBranch offset scale p q X L i * routedBranch offset scale p q X R (i+L.tips)

def routedDiagram (offset scale : ℝ) (p : G → ℝ) (q : ℕ → Mode G)
    (X : Finset (Fin m) → ℝ) : Tree m → ℕ → ℂ
  | .tip, _ => 1
  | .node _ L R, i => routedBranch offset scale p q X L i * routedBranch offset scale p q X R (i+L.tips)

private theorem fuse (l r a : Mode G) (u v : ℂ) :
    (∑ b : Mode G, ∑ c : Mode G, (if b+c=a then (1:ℂ) else 0) *
      (if b=l then u else 0) * (if c=r then v else 0)) =
    if a=l+r then u*v else 0 := by
  classical
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,ite_mul,zero_mul]
  simp [eq_comm]

/-- All internal species sums collapse by local character orthogonality,
including for trees with arbitrarily many independent sums. -/
theorem routes (offset scale : ℝ) (p : G → ℝ) (q : ℕ → Mode G)
    (X : Finset (Fin m) → ℝ) (T : Tree m) (i : ℕ) (a : Mode G) :
    SpeciesTree.diagramCurrent (localData offset scale p q X) T i a =
      (if a = block q i T.tips then routedDiagram offset scale p q X T i else 0) ∧
    SpeciesTree.branchCurrent (localData offset scale p q X) T i a =
      (if a = block q i T.tips then routedBranch offset scale p q X T i else 0) := by
  induction T generalizing i a with
  | tip =>
    simp [SpeciesTree.diagramCurrent,SpeciesTree.branchCurrent_tip,localData,
      routedDiagram,routedBranch,Tree.tips,block]
  | node j L R hl hr =>
    have hd (a : Mode G) : SpeciesTree.diagramCurrent (localData offset scale p q X) (.node j L R) i a =
        (if a = block q i (L.tips + R.tips) then routedDiagram offset scale p q X (.node j L R) i else 0) := by
      rw [SpeciesTree.diagramCurrent_node]
      simp only [fun b => (hl i b).2,fun c => (hr (i+L.tips) c).2]
      simp only [localData,shared_site_vertex,block_add,routedDiagram,fuse]
    refine ⟨hd a,?_⟩
    rw [SpeciesTree.branchCurrent_node]
    simp only [hd]
    simp only [localData,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Tree.tips]
    split_ifs with ha
    · rw [ha]
      simp only [routedBranch,routedDiagram,mul_assoc]
    · simp

/-- The actual calibrated phase-labelled Markov experiment vanishes on
forbidden external charge, and otherwise gives the complete scalar routed sum. -/
theorem observe_routes (offset scale : ℝ) (p : G → ℝ) (q : ℕ → Mode G)
    (X : Finset (Fin m) → ℝ) (S : Finset (Fin m)) (i : ℕ) (a : Mode G) :
    SpeciesTree.observe (localData offset scale p q X) S i a =
      if a = block q i (S.card+1) then ∑ T ∈ trees S, routedDiagram offset scale p q X T i else 0 := by
  rw [SpeciesTree.observe_eq_treeSum,SpeciesTree.treeSum]
  have ht (T : Tree m) (h : T ∈ trees S) : T.tips = S.card+1 := by
    rw [Tree.tips_eq,((mem_trees T S).mp h).junctions]
  split_ifs with ha
  · exact Finset.sum_congr rfl fun T h => by rw [(routes _ _ _ _ _ T i a).1,ht T h,if_pos ha]
  · exact Finset.sum_eq_zero fun T h => by rw [(routes _ _ _ _ _ T i a).1,ht T h,if_neg ha]

end
end MarkovScattering.ChargedSpectrum.Walk
