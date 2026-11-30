import MarkovScattering.SpeciesTreeWardPaths

/-! Each depth of the scalar line updates its new photon subsets by a
local kinetic entry times the inverse scalar propagator. A finite
four-phase transfer reads the line with one distinguished insertion. -/

namespace MarkovScattering.SpeciesTree.Ward

open Matrix GraphMomentum

noncomputable section

section Sweep

variable {P : Type*} [Fintype P] [DecidableEq P]

def seed (s : P) : P → ℂ := fun t => if t = s then 1 else 0

def jumpAt (rank : P → ℕ) (Q : Matrix P P ℂ) (n : ℕ) : Matrix P P ℂ :=
  fun s t => if rank t = n ∧ rank s < rank t then -Q s t / Q t t else 0

def sweepStep (rank : P → ℕ) (Q : Matrix P P ℂ) (n : ℕ) : Matrix P P ℂ :=
  1 + jumpAt rank Q n

def sweep (rank : P → ℕ) (Q : Matrix P P ℂ) : ℕ → List (Matrix P P ℂ)
  | 0 => []
  | n+1 => sweep rank Q n ++ [sweepStep rank Q (n+1)]

def push (v : P → ℂ) (w : List (Matrix P P ℂ)) : P → ℂ :=
  w.foldl (fun u M => u ᵥ* M) v

private theorem push_sweepStep (rank : P → ℕ) (Q : Matrix P P ℂ) (n : ℕ)
    (v : P → ℂ) (t : P) :
    (v ᵥ* sweepStep rank Q n) t = v t + (if rank t = n then
      -(∑ s ∈ lower rank t, v s * Q s t) / Q t t else 0) := by
  simp only [sweepStep,Matrix.vecMul_add,Matrix.vecMul_one,Pi.add_apply]
  congr 1
  by_cases ht : rank t = n
  · simp only [Matrix.vecMul,dotProduct,jumpAt,ht,true_and,lower,if_true,
      mul_ite,mul_zero,← Finset.sum_filter]
    rw [← Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · simp [Matrix.vecMul,dotProduct,jumpAt,ht]

/-- A rank sweep gives the same local current as the causal recursion,
before any marked insertion has been added. -/
theorem push_sweep_eq (rank : P → ℕ) (Q : Matrix P P ℂ) (s : P)
    (hS : rank s = 0) (n : ℕ) (t : P) :
    push (seed s) (sweep rank Q n) t =
      if rank t ≤ n then leftCurrent rank Q s t else 0 := by
  induction n generalizing t with
  | zero =>
    change seed s t = _
    by_cases h : t = s
    · subst t
      simp [seed,hS,leftCurrent_source]
    · by_cases h₀ : rank t = 0
      · rw [if_pos (Nat.le_of_eq h₀),leftCurrent_rec _ _ _ _ h]
        have hempty : lower rank t = ∅ := by simp [lower,h₀]
        simp [hempty,seed,h]
      · simp [seed,h,h₀]
  | succ n ih =>
    simp only [sweep,push,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (push (seed s) (sweep rank Q n) ᵥ* sweepStep rank Q (n+1)) t = _
    rw [push_sweepStep,ih]
    by_cases ht : rank t = n+1
    · have hne : t ≠ s := by
        intro he
        subst t
        omega
      rw [if_pos ht,if_neg (by omega),if_pos (by omega),zero_add,leftCurrent_rec _ _ _ _ hne]
      congr 2
      apply Finset.sum_congr rfl
      intro u hu
      have hu' : rank u < rank t := (Finset.mem_filter.mp hu).2
      rw [ih,if_pos (by omega)]
    · rw [if_neg ht,add_zero]
      have he : rank t ≤ n ↔ rank t ≤ n+1 := by omega
      simp only [he]

omit [DecidableEq P] in
private theorem pull_eq_mulVec (M : Matrix P P ℂ) (v : P → ℂ) :
    FourPhase.act M v = M *ᵥ v := rfl

omit [DecidableEq P] in
private theorem push_dot_applyWord (v f : P → ℂ) (w : List (Matrix P P ℂ)) :
    push v w ⬝ᵥ f = v ⬝ᵥ FourPhase.applyWord f w := by
  induction w generalizing v with
  | nil => rfl
  | cons M w ih =>
    change push (v ᵥ* M) w ⬝ᵥ f = v ⬝ᵥ fun s => FourPhase.act M (FourPhase.applyWord f w) s
    rw [ih,← Matrix.dotProduct_mulVec]
    rfl

omit [DecidableEq P] in
private theorem reverse_transpose_applyWord (f : P → ℂ) (w : List (Matrix P P ℂ)) :
    FourPhase.applyWord f (w.reverse.map Matrix.transpose) = push f w := by
  induction w generalizing f with
  | nil => rfl
  | cons M w ih =>
    rw [List.reverse_cons,List.map_append,applyWord_append]
    simp only [List.map_singleton,ih,FourPhase.applyWord,pull_eq_mulVec,Matrix.mulVec_transpose]
    rfl

/-- Forward rank sweep, one marked local matrix, then the mirrored outgoing
rank sweep. No resummed currents are used as transfer matrices. -/
def lineSteps (rank : P → ℕ) (bound : ℕ) (Qin Qout B : Matrix P P ℂ) :
    List (Matrix P P ℂ) :=
  sweep rank Qin bound ++ [B] ++
    (sweep (fun s => bound-rank s) Qoutᵀ bound).reverse.map Matrix.transpose

def lineObserve (rank : P → ℕ) (bound : ℕ) (Qin Qout B : Matrix P P ℂ) (s t : P) : ℂ :=
  let mats := lineSteps rank bound Qin Qout B
  calibration mats * FourPhase.observeWord (FourPhase.lift (seed t)) mats (s,0)

theorem lineSteps_stochastic (rank : P → ℕ) (bound : ℕ) (Qin Qout B : Matrix P P ℂ)
    (K : (P × Fin 4) → (P × Fin 4) → ℝ)
    (hK : K ∈ (lineSteps rank bound Qin Qout B).map FourPhase.kernel) :
    (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1 := by
  obtain ⟨M,_,rfl⟩ := List.mem_map.mp hK
  exact ⟨FourPhase.kernel_nonneg M,FourPhase.kernel_row M⟩

theorem lineObserve_eq_localCurrents (rank : P → ℕ) (bound : ℕ) (Qin Qout B : Matrix P P ℂ)
    (s t : P) (source : rank s = 0) (sink : rank t = bound) (upper : ∀ u, rank u ≤ bound) :
    lineObserve rank bound Qin Qout B s t =
      leftCurrent rank Qin s ⬝ᵥ (B *ᵥ rightCurrent rank bound Qout t) := by
  dsimp only [lineObserve]
  rw [FourPhase.observe_word]
  change calibration (lineSteps rank bound Qin Qout B) * (FourPhase.phase 0 * _ /
    calibration (lineSteps rank bound Qin Qout B)) = _
  simp only [FourPhase.phase,Matrix.cons_val_zero,one_mul,mul_div_cancel₀ _ (calibration_ne_zero _)]
  unfold lineSteps
  rw [applyWord_append,applyWord_append,reverse_transpose_applyWord]
  simp only [FourPhase.applyWord,pull_eq_mulVec]
  let h := B *ᵥ push (seed t) (sweep (fun s => bound-rank s) Qoutᵀ bound)
  change FourPhase.applyWord h (sweep rank Qin bound) s = _
  have hp : push (seed s) (sweep rank Qin bound) = leftCurrent rank Qin s := by
    funext u
    rw [push_sweep_eq rank Qin s source bound u,if_pos (upper u)]
  have hq : push (seed t) (sweep (fun s => bound-rank s) Qoutᵀ bound) =
      rightCurrent rank bound Qout t := by
    funext u
    rw [push_sweep_eq _ _ _ (by simp [sink]) _ _,
      if_pos (Nat.sub_le _ _)]
    rfl
  have he (v : P → ℂ) : seed s ⬝ᵥ v = v s := by
    simp [dotProduct,seed,ite_mul]
  calc
    _ = seed s ⬝ᵥ FourPhase.applyWord h (sweep rank Qin bound) := (he _).symm
    _ = push (seed s) (sweep rank Qin bound) ⬝ᵥ h := (push_dot_applyWord _ _ _).symm
    _ = _ := by rw [hp]; dsimp [h]; rw [hq]

end Sweep

section PhotonReadout

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def photonObserve (g : I → I → ℂ) (m : ℂ) (p k : I → ℂ)
    (q e : J → I → ℂ) (ε : I → ℂ) : ℂ :=
  lineObserve Finset.card (Fintype.card J)
    (kinetic g m (coupled p q e)) (kinetic g m (coupled (p+k) q e))
    (marked g (coupled p q e) (coupled (p+k) q e) ε) ∅ Finset.univ

theorem photonObserve_eq_amplitude (g : I → I → ℂ) (m : ℂ) (p k : I → ℂ)
    (q e : J → I → ℂ) (ε : I → ℂ) :
    photonObserve g m p k q e ε = photonAmplitude g m p k q e ε :=
  lineObserve_eq_localCurrents _ _ _ _ _ _ _ rfl Finset.card_univ Finset.card_le_univ

theorem photonObserve_ward (g : I → I → ℂ) (m : ℂ) (p k : I → ℂ) (q e : J → I → ℂ)
    (onIn : virtuality g m p q ∅ = 0)
    (onOut : virtuality g m (p+k) q Finset.univ = 0)
    (offIn : ∀ S, S ≠ ∅ → virtuality g m p q S ≠ 0)
    (offOut : ∀ S, S ≠ Finset.univ → virtuality g m (p+k) q S ≠ 0) :
    photonObserve g m p k q e k = 0 := by
  rw [photonObserve_eq_amplitude]
  exact photonAmplitude_ward g m p k q e onIn onOut offIn offOut

end PhotonReadout
end
end MarkovScattering.SpeciesTree.Ward
