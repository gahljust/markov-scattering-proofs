import MarkovScattering.SpeciesTreeContact

namespace MarkovScattering.SpeciesTree.Contact

open GraphMomentum

noncomputable section

variable {p : ℕ} {L J A : Type*}

def Config (A : Type*) : Shape p L J → Type _
  | .leaf _ => A
  | .node k _ c => (A × (Fin (k.val+2) → A)) × ((i : Fin (k.val+2)) → Config A (c i))

instance configFintype [Fintype A] (T : Shape p L J) : Fintype (Config A T) := by
  induction T with
  | leaf => exact inferInstanceAs (Fintype A)
  | node k j c ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((A × (Fin (k.val+2) → A)) × ((i : Fin (k.val+2)) → Config A (c i))))

instance configDecidableEq [DecidableEq A] (T : Shape p L J) : DecidableEq (Config A T) := Classical.decEq _

def output : (T : Shape p L J) → Config A T → A
  | .leaf _, q => q
  | .node _ _ _, q => q.1.1

variable [DecidableEq A]

/-- A local gate for the contact and one gate for each actual child
attachment. There is no auxiliary internal propagator at a contact. -/
def localFactors (d : LocalData p L J A) : (T : Shape p L J) → Config A T → List ℂ
  | .leaf l, q => [d.external l q]
  | .node k j c, q =>
    [d.vertex k j (fun i => (c i).word) q.1.1 q.1.2] ++
      (List.ofFn fun i => connection d (c i) (q.1.2 i) (output (c i) (q.2 i))) ++
      (List.ofFn fun i => localFactors d (c i) (q.2 i)).flatten

def factorCount : Shape p L J → ℕ
  | .leaf _ => 1
  | .node k _ c => 1 + (k.val+2) + ∑ i, factorCount (c i)

theorem localFactors_length (d : LocalData p L J A) (T : Shape p L J) (q : Config A T) :
    (localFactors d T q).length = factorCount T := by
  induction T with
  | leaf => rfl
  | node k j c ih =>
    simp only [localFactors,factorCount,List.length_append,List.length_cons,List.length_nil,
      List.length_ofFn,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,ih]

variable [Fintype A]

private theorem sum_output (T : Shape p L J) (f : A → ℂ) (g : Config A T → ℂ) :
    (∑ q, f (output T q) * g q) = ∑ a, f a * ∑ q, if output T q = a then g q else 0 := by
  symm
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => by simp)

theorem localContraction_eq_current (d : LocalData p L J A) (T : Shape p L J) (a : A) :
    (∑ q : Config A T, if output T q = a then (localFactors d T q).prod else 0) = current d T a := by
  induction T generalizing a with
  | leaf => simp [Config,output,localFactors,current]
  | node k j c ih =>
    change (∑ q : (A × (Fin (k.val+2) → A)) × ((i : Fin (k.val+2)) → Config A (c i)),
      if q.1.1 = a then (localFactors d (.node k j c) q).prod else 0) = _
    simp only [Fintype.sum_prod_type, current]
    let F (x : A) (q : Fin (k.val+2) → A) (u : (i : Fin (k.val+2)) → Config A (c i)) :=
      (localFactors d (.node k j c) ((x,q),u)).prod
    change (∑ x, ∑ q, ∑ u, if x = a then F x q u else 0) = _
    have h (x : A) : (∑ q, ∑ u, if x = a then F x q u else 0) =
        if x = a then ∑ q, ∑ u, F x q u else 0 := by
      by_cases h : x = a <;> simp [h]
    simp_rw [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    apply Finset.sum_congr rfl
    intro q _
    simp only [F,localFactors,List.prod_append,List.prod_cons,List.prod_nil,mul_one,
      List.prod_ofFn,List.prod_flatten,List.map_ofFn,Function.comp_apply]
    have hk (i : Fin (k.val+2)) :
        (∑ r : Config A (c i), connection d (c i) (q i) (output (c i) r) *
          (localFactors d (c i) r).prod) =
        ∑ b, connection d (c i) (q i) b * current d (c i) b := by
      rw [sum_output]
      simp_rw [ih]
    simp_rw [← hk]
    rw [Fintype.prod_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.prod_mul_distrib,mul_assoc]

section Experiment
variable [Fintype L] [Fintype J]

abbrev TreeFor (p : ℕ) (J : Type*) [Fintype J] (w : List L) :=
  {T : Shape p L J // T ∈ trees w}

abbrev Configuration (p : ℕ) (J A : Type*) [Fintype J] (w : List L) :=
  Σ T : TreeFor p J w, Config A T.val

abbrev ExperimentState (p : ℕ) (J A : Type*) [Fintype J] (w : List L) :=
  Option (Configuration p J A w)

def allocate (w : List L) : ExperimentState p J A w → ExperimentState p J A w → ℂ
  | none, some _ => 1
  | _, _ => 0

def gateCount (p : ℕ) (J : Type*) [Fintype J] (w : List L) : ℕ :=
  (trees (p := p) (J := J) w).sup factorCount

def paddedFactors (d : LocalData p L J A) (w : List L) (q : Configuration p J A w) : List ℂ :=
  localFactors d q.1.val q.2 ++ List.replicate (gateCount p J w - factorCount q.1.val) 1

omit [Fintype A] in
private theorem paddedFactors_length (d : LocalData p L J A) (w : List L)
    (q : Configuration p J A w) :
    (paddedFactors d w q).length = gateCount p J w := by
  have h : factorCount q.1.val ≤ gateCount p J w := Finset.le_sup q.1.property
  simp only [paddedFactors,List.length_append,List.length_replicate,localFactors_length]
  omega

def gate (d : LocalData p L J A) (w : List L) (k : Fin (gateCount p J w)) :
    ExperimentState p J A w → ℂ
  | none => 1
  | some q => (paddedFactors d w q).get (Fin.cast (paddedFactors_length d w q).symm k)

omit [Fintype A] in
private theorem prod_gate (d : LocalData p L J A) (w : List L) (q : Configuration p J A w) :
    (∏ k, gate d w k (some q)) = (localFactors d q.1.val q.2).prod := by
  change (∏ k, (paddedFactors d w q).get (finCongr (paddedFactors_length d w q).symm k)) = _
  rw [Equiv.prod_comp,← List.prod_ofFn,List.ofFn_get]
  simp [paddedFactors]

def endpoint (w : List L) (a : A) : ExperimentState p J A w → ℂ
  | none => 0
  | some q => if output q.1.val q.2 = a then 1 else 0

/-- One stochastic experiment first chooses a shape and its independent
species slots, then applies the local contact and edge gates. Extra time
slots are identity gates, so they do not insert propagators. -/
def experiments (d : LocalData p L J A) (w : List L) :
    List (ExperimentState p J A w → ExperimentState p J A w → ℂ) := by
  classical
  exact allocate w :: indexedDiagonalSteps (gate d w)

/-- The actual kernels at all time slots are nonnegative and have unit rows. -/
def kernels (d : LocalData p L J A) (w : List L) :
    List ((ExperimentState p J A w × Fin 4) → (ExperimentState p J A w × Fin 4) → ℝ) := by
  classical
  exact (experiments d w).map FourPhase.kernel

theorem kernels_stochastic (d : LocalData p L J A) (w : List L)
    (P : (ExperimentState p J A w × Fin 4) → (ExperimentState p J A w × Fin 4) → ℝ)
    (hP : P ∈ kernels d w) :
    (∀ a b, 0 ≤ P a b) ∧ ∀ a, ∑ b, P a b = 1 := by
  classical
  unfold kernels at hP
  obtain ⟨M,_,rfl⟩ := List.mem_map.mp hP
  exact ⟨FourPhase.kernel_nonneg M,FourPhase.kernel_row M⟩

def observe (d : LocalData p L J A) (w : List L) (a : A) : ℂ := by
  classical
  let mats := experiments d w
  exact calibration mats * FourPhase.observeWord (FourPhase.lift (endpoint w a)) mats (none,0)

theorem observe_eq_treeSum (d : LocalData p L J A) (w : List L) (a : A) :
    observe d w a = treeSum d w a := by
  classical
  dsimp only [observe]
  rw [FourPhase.observe_word]
  change calibration (experiments d w) * (FourPhase.phase 0 * _ / calibration (experiments d w)) = _
  simp only [FourPhase.phase,Matrix.cons_val_zero,one_mul,mul_div_cancel₀ _ (calibration_ne_zero _)]
  change FourPhase.act (allocate w) (FourPhase.applyWord (endpoint w a)
    (indexedDiagonalSteps (gate d w))) none = _
  simp only [FourPhase.act,Fintype.sum_option,allocate,zero_add,one_mul,
    apply_indexedDiagonalSteps,prod_gate,endpoint,mul_ite,mul_one,mul_zero]
  rw [Fintype.sum_sigma]
  simp_rw [localContraction_eq_current]
  exact Finset.sum_attach (trees w) (fun T => current d T a)

end Experiment
end
end MarkovScattering.SpeciesTree.Contact
