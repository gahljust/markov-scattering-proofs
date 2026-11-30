import MarkovScattering.TreeTomographyHeight
import MarkovScattering.SpeciesTreeContactMarkov

/-! Finite tomography data can be obtained from calibrated positive Markov
readings of individual trees. The shape is fixed by the experiment, and
all transition factors are supplied one tensor at a time. -/

namespace MarkovScattering.TreeTomography

open GraphMomentum
open SpeciesTree.Contact

noncomputable section

variable {L O B : Type*} [Fintype B] [DecidableEq B]

/-- Species coordinate vector, used to extract local tensor entries. -/
def basisSpecies (a : B) : B → ℂ := fun b => if a = b then 1 else 0

theorem speciesBasis_expand (v : B → ℂ) :
    (∑ b, v b • basisSpecies b) = v := by
  funext c
  simp [basisSpecies,Finset.sum_apply,Pi.smul_apply,mul_ite]

private def children {X : Type*} (l r : X) : Fin 2 → X :=
  Fin.cons l (fun _ => r)

private def childrenEquiv (B : Type*) : B × B ≃ (Fin 2 → B) where
  toFun p := children p.1 p.2
  invFun q := (q 0,q 1)
  left_inv p := by cases p; rfl
  right_inv q := by funext i; fin_cases i <;> rfl

/-- Each labelled resolved binary tree is a shape of the native contact
constructor, here with arity two at every junction. -/
def resolvedShape : Tree L O → Shape 1 L O
  | .leaf l => .leaf l
  | .node o l r => .node 0 o (children (resolvedShape l) (resolvedShape r))

/-- The contact model uses the given input preparations and local vertex
entries. Identity wires preserve the same finite species space throughout. -/
def resolvedData (M : Model L O ℂ (B → ℂ)) : LocalData 1 L O B where
  external := M.prepare
  vertex := fun k o _ a q => by
    have h : k = 0 := Subsingleton.elim _ _
    subst k
    exact M.vertex o (basisSpecies (q 0)) (basisSpecies (q 1)) a
  propagator := fun _ a => basisSpecies a

private theorem resolved_vertex (M : Model L O ℂ (B → ℂ)) (o : O)
    (v w : B → ℂ) (a : B) :
    M.vertex o v w a =
      ∑ l, ∑ r, M.vertex o (basisSpecies l) (basisSpecies r) a * v l * w r := by
  calc
    _ = M.vertex o (∑ l, v l • basisSpecies l) (∑ r, w r • basisSpecies r) a := by
      rw [speciesBasis_expand,speciesBasis_expand]
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

omit [Fintype B] in
private theorem resolved_connection (M : Model L O ℂ (B → ℂ)) (T : Shape 1 L O) (a b : B) :
    connection (resolvedData M) T a b = basisSpecies a b := by
  cases T <;> rfl

theorem resolvedCurrent_eq_state (M : Model L O ℂ (B → ℂ)) (t : Tree L O) :
    current (resolvedData M) (resolvedShape t) = M.state t := by
  induction t with
  | leaf => rfl
  | node o l r ihL ihR =>
    funext a
    let C : Fin 2 → Shape 1 L O := children (resolvedShape l) (resolvedShape r)
    simp only [resolvedShape,current,Model.state]
    change (∑ q : Fin 2 → B,
      M.vertex o (basisSpecies (q 0)) (basisSpecies (q 1)) a *
        ∏ k : Fin 2, ∑ b, connection (resolvedData M) (C k) (q k) b *
          current (resolvedData M) (C k) b) = _
    simp only [Fin.prod_univ_two,resolved_connection,basisSpecies,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    change (∑ q : Fin 2 → B, M.vertex o (basisSpecies (q 0)) (basisSpecies (q 1)) a *
      (current (resolvedData M) (resolvedShape l) (q 0) *
       current (resolvedData M) (resolvedShape r) (q 1))) = _
    rw [ihL,ihR,← (childrenEquiv B).sum_comp,Fintype.sum_prod_type,resolved_vertex]
    simp [childrenEquiv,children,mul_assoc]

abbrev ResolvedRegister (B : Type*) (t : Tree L O) := Option (Config B (resolvedShape t))

def resolvedAllocate (t : Tree L O) : ResolvedRegister B t → ResolvedRegister B t → ℂ
  | none, some _ => 1
  | _, _ => 0

def resolvedGate (M : Model L O ℂ (B → ℂ)) (t : Tree L O)
    (k : Fin (factorCount (resolvedShape t))) : ResolvedRegister B t → ℂ
  | none => 1
  | some q => (localFactors (resolvedData M) (resolvedShape t) q).get
      (Fin.cast (localFactors_length _ _ q).symm k)

omit [Fintype B] in
private theorem resolvedGate_prod (M : Model L O ℂ (B → ℂ)) (t : Tree L O)
    (q : Config B (resolvedShape t)) :
    (∏ k, resolvedGate M t k (some q)) = (localFactors (resolvedData M) (resolvedShape t) q).prod := by
  let w := localFactors (resolvedData M) (resolvedShape t) q
  change (∏ k, w.get (finCongr (localFactors_length _ _ q).symm k)) = w.prod
  rw [Equiv.prod_comp,← List.prod_ofFn,List.ofFn_get]

/-- The output covector is one more local gate on the root species. -/
def boundaryGate (M : Model L O ℂ (B → ℂ)) (t : Tree L O) : ResolvedRegister B t → ℂ
  | none => 1
  | some q => M.out (basisSpecies (output (resolvedShape t) q))

def resolvedSteps (M : Model L O ℂ (B → ℂ)) (t : Tree L O) :
    List (ResolvedRegister B t → ResolvedRegister B t → ℂ) :=
  resolvedAllocate t :: indexedDiagonalSteps (resolvedGate M t) ++ [diagonalFactor (boundaryGate M t)]

def resolvedDetector (t : Tree L O) : ResolvedRegister B t → ℂ
  | none => 0
  | some _ => 1

/-- The actual kernels are stochastic; initialization and every local
leaf, vertex, wire and boundary gate use the same phase construction. -/
theorem resolvedSteps_stochastic (M : Model L O ℂ (B → ℂ)) (t : Tree L O)
    (P : (ResolvedRegister B t × Fin 4) → (ResolvedRegister B t × Fin 4) → ℝ)
    (h : P ∈ (resolvedSteps M t).map FourPhase.kernel) :
    (∀ s s', 0 ≤ P s s') ∧ ∀ s, ∑ s', P s s' = 1 := by
  obtain ⟨N,_,rfl⟩ := List.mem_map.mp h
  exact ⟨FourPhase.kernel_nonneg N,FourPhase.kernel_row N⟩

def resolvedObserve (M : Model L O ℂ (B → ℂ)) (t : Tree L O) : ℂ :=
  let mats := resolvedSteps M t
  calibration mats * FourPhase.observeWord (FourPhase.lift (resolvedDetector t)) mats (none,0)

theorem resolvedObserve_eq_reading (M : Model L O ℂ (B → ℂ)) (t : Tree L O) :
    resolvedObserve M t = M.reading t := by
  dsimp only [resolvedObserve]
  rw [FourPhase.observe_word]
  change calibration (resolvedSteps M t) * (FourPhase.phase 0 * _ / calibration (resolvedSteps M t)) = _
  simp only [FourPhase.phase,Matrix.cons_val_zero,one_mul,mul_div_cancel₀ _ (calibration_ne_zero _)]
  change FourPhase.act (resolvedAllocate t) (FourPhase.applyWord (resolvedDetector t)
    (indexedDiagonalSteps (resolvedGate M t) ++ [diagonalFactor (boundaryGate M t)])) none = _
  rw [applyWord_append]
  have hboundary : FourPhase.applyWord (resolvedDetector t) [diagonalFactor (boundaryGate M t)] =
      fun u => boundaryGate M t u * resolvedDetector t u := by
    funext u
    simp only [FourPhase.applyWord,act_diagonalFactor]
  rw [hboundary]
  simp only [FourPhase.act,Fintype.sum_option,resolvedAllocate,zero_mul,zero_add,one_mul,
    apply_indexedDiagonalSteps,resolvedGate_prod,boundaryGate,resolvedDetector,mul_one]
  let T := resolvedShape t
  let f (b : B) := M.out (basisSpecies b)
  let W (q : Config B T) := (localFactors (resolvedData M) T q).prod
  have h : (∑ q : Config B T, W q * f (output T q)) =
      ∑ b, f b * ∑ q : Config B T, if output T q = b then W q else 0 := by
    symm
    simp_rw [Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])
  change (∑ q : Config B T, W q * f (output T q)) = _
  rw [h]
  simp_rw [W,localContraction_eq_current]
  rw [show current (resolvedData M) T = M.state t from resolvedCurrent_eq_state M t]
  have hg := congrArg M.out (speciesBasis_expand (M.state t))
  simpa [map_sum,map_smul,smul_eq_mul,Model.reading,f,mul_comm] using hg

/-- A finite full-rank sequence of phase readings certifies every unseen
resolved experiment in the same finite-species model. -/
theorem finite_phase_data_predict {I : Type*} [Fintype I] [DecidableEq I]
    (M : Model L O ℂ (B → ℂ)) (frame : Frame L O I)
    (dimension : Fintype.card B ≤ Fintype.card I)
    (regular : IsUnit (frame.hankel (resolvedObserve M)).det) (t : Tree L O) :
    (frame.data (resolvedObserve M)).predict t = resolvedObserve M t := by
  have h : resolvedObserve M = M.reading := funext (resolvedObserve_eq_reading M)
  rw [h] at regular ⊢
  exact M.predict_eq_reading frame (by simpa only [Module.finrank_fintype_fun_eq_card] using dimension) regular t

/-- If the tested phase tables agree between two species realizations, then
all their resolved phase readings agree at every multiplicity. -/
theorem phase_agreements_iff_finite_data {C I : Type*} [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    (M : Model L O ℂ (B → ℂ)) (N : Model L O ℂ (C → ℂ)) (frame : Frame L O I)
    (dM : Fintype.card B ≤ Fintype.card I) (dN : Fintype.card C ≤ Fintype.card I)
    (regular : IsUnit (frame.hankel (resolvedObserve M)).det) :
    resolvedObserve M = resolvedObserve N ↔
      frame.data (resolvedObserve M) = frame.data (resolvedObserve N) := by
  have hM : resolvedObserve M = M.reading := funext (resolvedObserve_eq_reading M)
  have hN : resolvedObserve N = N.reading := funext (resolvedObserve_eq_reading N)
  rw [hM,hN] at ⊢
  rw [hM] at regular
  exact agreements_iff_finite_data M frame N
    (by simpa only [Module.finrank_fintype_fun_eq_card] using dM)
    (by simpa only [Module.finrank_fintype_fun_eq_card] using dN) regular

/-- The dimension bound gives a finite collection of resolved phase
readings even without a previously known regular frame, when the
interaction and preparation alphabets are finite. -/
theorem phase_agreements_iff_bounded_height {C : Type*} [Fintype C] [DecidableEq C]
    (M : Model L O ℂ (B → ℂ)) (N : Model L O ℂ (C → ℂ)) :
    (∀ t, resolvedObserve M t = resolvedObserve N t) ↔
      ∀ t, t.height ≤ Fintype.card B + Fintype.card C → resolvedObserve M t = resolvedObserve N t := by
  simp_rw [resolvedObserve_eq_reading]
  simpa only [Module.finrank_fintype_fun_eq_card] using agreements_iff_bounded_height M N

section FiniteTests
variable [Fintype L] [Fintype O]

/-- The finite test set generated solely from the preparation and vertex
alphabets, with no sampling of hidden states or known regular frame. -/
def resolvedTests (h : ℕ) : Finset (Tree L O) := by
  classical
  induction h with
  | zero => exact Finset.univ.image Tree.leaf
  | succ _ previous =>
    exact Finset.univ.image Tree.leaf ∪ Finset.univ.biUnion fun o =>
      (previous ×ˢ previous).image fun p => Tree.node o p.1 p.2

theorem mem_resolvedTests (h : ℕ) (t : Tree L O) :
    t ∈ resolvedTests h ↔ t.height ≤ h := by
  classical
  induction h generalizing t with
  | zero => cases t <;> simp [resolvedTests,Tree.height]
  | succ h ih =>
    cases t with
    | leaf a => simp [resolvedTests,Tree.height]
    | node o l r =>
      constructor
      · intro ht
        rcases Finset.mem_union.mp ht with hl | hn
        · obtain ⟨_,_,he⟩ := Finset.mem_image.mp hl
          cases he
        · obtain ⟨o',_,ho⟩ := Finset.mem_biUnion.mp hn
          obtain ⟨⟨l',r'⟩,hp,he⟩ := Finset.mem_image.mp ho
          have hpair := Finset.mem_product.mp hp
          cases he
          exact Nat.succ_le_succ (max_le ((ih _).1 hpair.1) ((ih _).1 hpair.2))
      · intro ht
        have hm : max l.height r.height ≤ h := Nat.le_of_succ_le_succ ht
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨(l,r),Finset.mem_product.mpr
            ⟨(ih _).2 ((le_max_left _ _).trans hm),(ih _).2 ((le_max_right _ _).trans hm)⟩,rfl⟩⟩)

theorem phase_agreements_iff_on_resolvedTests {C : Type*} [Fintype C] [DecidableEq C]
    (M : Model L O ℂ (B → ℂ)) (N : Model L O ℂ (C → ℂ)) :
    (∀ t, resolvedObserve M t = resolvedObserve N t) ↔
      ∀ t ∈ resolvedTests (Fintype.card B + Fintype.card C),
        resolvedObserve M t = resolvedObserve N t := by
  simpa only [mem_resolvedTests] using phase_agreements_iff_bounded_height M N

end FiniteTests

private def nonassociativeVertex : (Bool → ℂ) →ₗ[ℂ] (Bool → ℂ) →ₗ[ℂ] (Bool → ℂ) where
  toFun u :=
    { toFun := fun v b => u (!b) * v false
      map_add' := by intro x y; funext b; simp [mul_add]
      map_smul' := by intro c v; funext b; simp [smul_eq_mul, mul_left_comm] }
  map_add' := by
    intro x y
    ext v b
    simp [add_mul]
  map_smul' := by
    intro c u
    ext v b
    simp [smul_eq_mul,mul_assoc]

private def unresolvedModel (opposite : Bool) : Model Unit Unit ℂ (Bool → ℂ) where
  prepare := fun _ => basisSpecies false
  vertex := fun _ => if opposite then nonassociativeVertex.flip else nonassociativeVertex
  out := LinearMap.proj false

private def leftFourPoint : Tree Unit Unit :=
  .node () (.node () (.leaf ()) (.leaf ())) (.leaf ())

private def rightFourPoint : Tree Unit Unit :=
  .node () (.leaf ()) (.node () (.leaf ()) (.leaf ()))

/-- Summing the two planar cubic shapes can hide a difference between
resolved models, even with one preparation and one vertex label. -/
theorem unresolved_fourPoint_can_hide_resolved_difference :
    ∃ M N : Model Unit Unit ℂ (Bool → ℂ),
      resolvedObserve M leftFourPoint + resolvedObserve M rightFourPoint =
        resolvedObserve N leftFourPoint + resolvedObserve N rightFourPoint ∧
        resolvedObserve M leftFourPoint ≠ resolvedObserve N leftFourPoint := by
  refine ⟨unresolvedModel false,unresolvedModel true,?_⟩
  simp only [resolvedObserve_eq_reading]
  norm_num [unresolvedModel,leftFourPoint,rightFourPoint,Model.reading,Model.state,
    nonassociativeVertex,basisSpecies]

end
end MarkovScattering.TreeTomography
