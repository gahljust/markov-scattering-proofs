import MarkovScattering.GraphMomentumVertices
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace MarkovScattering.GraphMomentum

noncomputable section

variable {L : Type*} [Fintype L]

/-- A finite internal index gets its own register code. The spare code means
the encoding also works when the label type is empty. No additive operations
are imposed on the physical labels. -/
abbrev IndexCode (L : Type*) [Fintype L] := ZMod (Fintype.card L + 1)

def indexCode (a : L) : IndexCode L := ((Fintype.equivFin L a).val : ℕ)

theorem indexCode_injective : Function.Injective (indexCode (L := L)) := by
  intro a b he
  have hv := congrArg ZMod.val he
  simp only [indexCode] at hv
  rw [ZMod.val_natCast_of_lt ((Fintype.equivFin L a).isLt.trans (Nat.lt_succ_self _)),
    ZMod.val_natCast_of_lt ((Fintype.equivFin L b).isLt.trans (Nat.lt_succ_self _))] at hv
  exact (Fintype.equivFin L).injective (Fin.ext hv)

/-- The draw on an edge consists of a momentum and independent source and
target indices. The propagator may be any matrix entry in those indices. -/
abbrev IndexedSample (K L : Type*) := K × (L × L)

abbrev IndexedSlot (K L : Type*) [Fintype L] := K × (IndexCode L × IndexCode L)

def sampleCode {K : Type*} (a : IndexedSample K L) : IndexedSlot K L :=
  (a.1,indexCode a.2.1,indexCode a.2.2)

theorem sampleCode_injective {K : Type*} : Function.Injective (sampleCode (K := K) (L := L)) := by
  intro a b h
  exact Prod.ext (congrArg (fun p : IndexedSlot K L => p.1) h) (Prod.ext
    (indexCode_injective (congrArg (fun p => p.2.1) h))
    (indexCode_injective (congrArg (fun p => p.2.2) h)))

variable {E V K : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K] [AddCommGroup K]

abbrev IndexedRegister (V E K L : Type*) [Fintype L] :=
  Register (V → K) E (IndexedSlot K L)

/-- The local tensor takes its own momentum balance and a signed momentum
and internal label for each incident end flag. -/
abbrev IndexedVertexFactors (s t : E → V) (K L : Type*) :=
  ∀ v, K → (IncidentEnds s t v → K × L) → ℂ

def indexedEnd (a : IndexedSample K L) (target : Bool) : K × L :=
  if target then (a.1,a.2.2) else (-a.1,a.2.1)

def indexedEnds (s t : E → V) (q : E → IndexedSample K L) (v : V) :
    IncidentEnds s t v → K × L :=
  fun h => indexedEnd (q h.val.1) h.val.2

private def decodeEnd (s t : E → V) (r : E → IndexedSlot K L) (v : V)
    (h : IncidentEnds s t v) : Option (K × L) :=
  (Function.partialInv sampleCode (r h.val.1)).map (fun a => indexedEnd a h.val.2)

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] in
private theorem decodeEnd_code (s t : E → V) (q : E → IndexedSample K L)
    (v : V) (h : IncidentEnds s t v) :
    decodeEnd s t (fun e => sampleCode (q e)) v h = some (indexedEnds s t q v h) := by
  rw [decodeEnd,Function.partialInv_left sampleCode_injective]
  rfl

/-- The vertex gate decodes only its own incident slots. Off-code states
receive zero local weight if one of these slots cannot be decoded. -/
def indexedVertexWeight (s t : E → V) (g : IndexedVertexFactors s t K L)
    (v : V) (u : IndexedRegister V E K L) : ℂ := by
  classical
  exact if h : ∀ flag : IncidentEnds s t v, (decodeEnd s t u.2 v flag).isSome then
      g v (u.1 v) (fun flag => (decodeEnd s t u.2 v flag).get (h flag))
    else 0

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] in
@[simp] theorem indexedVertexWeight_code (s t : E → V) (g : IndexedVertexFactors s t K L)
    (v : V) (b : V → K) (q : E → IndexedSample K L) :
    indexedVertexWeight s t g v (b,fun e => sampleCode (q e)) =
      g v (b v) (indexedEnds s t q v) := by
  classical
  have h : ∀ flag : IncidentEnds s t v,
      (decodeEnd s t (fun e => sampleCode (q e)) v flag).isSome := by
    intro flag
    rw [decodeEnd_code]
    rfl
  unfold indexedVertexWeight
  rw [dif_pos h]
  apply congrArg (g v (b v))
  funext flag
  simp only [decodeEnd_code,Option.get_some]

/-- Edges draw full matrix indices locally, and each vertex applies only
its local tensor in a separate diagonal step. -/
def indexedGraphSteps (s t : E → V) (w : E → IndexedSample K L → ℂ)
    (g : IndexedVertexFactors s t K L) :
    List (IndexedRegister V E K L → IndexedRegister V E K L → ℂ) :=
  codedEdgeSteps (fun e a => incidence (s e) (t e) a.1) sampleCode w ++
    indexedDiagonalSteps (indexedVertexWeight s t g)

theorem indexedGraphSteps_stochastic (s t : E → V) (w : E → IndexedSample K L → ℂ)
    (g : IndexedVertexFactors s t K L)
    (P : (IndexedRegister V E K L × Fin 4) → (IndexedRegister V E K L × Fin 4) → ℝ)
    (hP : P ∈ (indexedGraphSteps s t w g).map FourPhase.kernel) :
    (∀ a b, 0 ≤ P a b) ∧ ∀ a, ∑ b, P a b = 1 := by
  obtain ⟨A,_,rfl⟩ := List.mem_map.mp hP
  exact ⟨FourPhase.kernel_nonneg A,FourPhase.kernel_row A⟩

def indexedReadout (s t : E → V) (w : E → IndexedSample K L → ℂ)
    (g : IndexedVertexFactors s t K L) (x : V → K) : ℂ :=
  let mats := indexedGraphSteps s t w g
  calibration mats * FourPhase.observeWord
    (FourPhase.lift (fun u : IndexedRegister V E K L => if u.1 = x then 1 else 0)) mats (0,0)

/-- The ordinary independent contraction of edge matrix entries with vertex
tensor entries, constrained only in the momentum coordinates. -/
def indexedConstrainedSum (s t : E → V) (w : E → IndexedSample K L → ℂ)
    (g : IndexedVertexFactors s t K L) (x : V → K) : ℂ :=
  ∑ q : E → IndexedSample K L, if (∑ i, incidence (s i) (t i) (q i).1) = x then
    (∏ i, w i (q i)) * ∏ v, g v (x v) (indexedEnds s t q v)
    else 0

theorem indexedReadout_eq_contraction (s t : E → V) (w : E → IndexedSample K L → ℂ)
    (g : IndexedVertexFactors s t K L) (x : V → K) :
    indexedReadout s t w g x = indexedConstrainedSum s t w g x := by
  dsimp only [indexedReadout]
  rw [FourPhase.observe_word]
  change calibration (indexedGraphSteps s t w g) *
    (FourPhase.phase 0 * _ / calibration (indexedGraphSteps s t w g)) = _
  simp only [FourPhase.phase,Matrix.cons_val_zero,one_mul,mul_div_cancel₀ _ (calibration_ne_zero _)]
  rw [indexedGraphSteps,applyWord_append,apply_codedEdgeSteps]
  unfold indexedConstrainedSum
  apply Finset.sum_congr rfl
  intro q _
  simp only [zero_add,apply_indexedDiagonalSteps,indexedVertexWeight_code]
  by_cases h : (∑ i, incidence (s i) (t i) (q i).1) = x
  · simp only [h,if_pos,mul_one]
  · simp only [h,ite_false,mul_zero]

/-- The source and target end labels are retained as separate indices on
each edge, including when both ends meet the same vertex. -/
def endIndex (r : E → L × L) (flag : E × Bool) : L :=
  if flag.2 then (r flag.1).2 else (r flag.1).1

def freezeVertexIndices (s t : E → V) (g : IndexedVertexFactors s t K L)
    (r : E → L × L) : VertexFactors s t K :=
  fun v k q => g v k (fun h => (q h, endIndex r h.val))

theorem indexedReadout_eq_sum_registeredReadout (s t : E → V)
    (w : E → IndexedSample K L → ℂ) (g : IndexedVertexFactors s t K L) (x : V → K) :
    indexedReadout s t w g x =
      ∑ r : E → L × L,
        registeredReadout s t (fun e q => w e (q,r e)) (freezeVertexIndices s t g r) x := by
  classical
  rw [indexedReadout_eq_contraction,indexedConstrainedSum]
  simp_rw [registeredReadout_eq_constrainedVertexSum,constrainedVertexSum]
  let e : ((E → L × L) × (E → K)) ≃ (E → IndexedSample K L) :=
    { toFun := fun p i => (p.2 i,p.1 i)
      invFun := fun q => (fun i => (q i).2, fun i => (q i).1)
      left_inv := by intro p; cases p; rfl
      right_inv := by intro q; rfl }
  rw [← e.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  have h : ∀ v, indexedEnds s t (fun i => (q i,r i)) v =
      fun (flag : IncidentEnds s t v) => (signedEnds s t q v flag,endIndex r flag.val) := by
    intro v
    funext flag
    cases hf : flag.val.2 <;> simp [indexedEnds,indexedEnd,signedEnds,endIndex,hf]
  simp [e,freezeVertexIndices,h]


end

end MarkovScattering.GraphMomentum
