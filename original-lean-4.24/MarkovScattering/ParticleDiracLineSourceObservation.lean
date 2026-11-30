import MarkovScattering.ParticleDiracLineSourceLimit
import MarkovScattering.ParticleDiracLineMarkov

/-! The coefficient of the single affine source inverse is the same
local signed electron-line measurement, with the permutation label stored
as a reversed photon word. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix Filter Topology
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def affineWord (G : Finset J → SpinMatrix) (V : J → SpinMatrix) : List J → List SpinMatrix
  | [] => []
  | j::l => affineWord G V l ++ [V j,G ((j::l).toFinset)]

omit [Fintype J] in
theorem affineWord_length (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (l : List J) :
    (affineWord G V l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [affineWord,ih,Nat.mul_add]

omit [Fintype J] in
theorem push_affineWord (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u : Spinor) (l : List J) :
    push u (affineWord G V l) = responseWord G V u l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [affineWord,responseWord,push,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change G ((j::l).toFinset) *ᵥ (V j *ᵥ push u (affineWord G V l)) = _
    rw [ih]

abbrev ReverseOrder (J : Type*) [Fintype J] [DecidableEq J] :=
  {l : List J // l ∈ orders (Finset.univ : Finset J)}

private theorem gateCount (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (w : ReverseOrder J) :
    (affineWord G V w.val).length = 2 * Fintype.card J := by
  have hw := (mem_orders _ _).1 w.property
  rw [affineWord_length,← List.toFinset_card_of_nodup hw.1,hw.2,Finset.card_univ]

def affineSchedule (G : Finset J → SpinMatrix) (V : J → SpinMatrix) :
    List (ReverseOrder J → SpinMatrix) :=
  List.ofFn (fun i : Fin (2*Fintype.card J) => fun w =>
    (affineWord G V w.val).get (Fin.cast (gateCount G V w).symm i))

/-- One positive block experiment with one local gate per photon insertion
and one per subsequent internal propagator. An amputated final step
is an identity. -/
def affineResponseObserve (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u v : Spinor) : ℂ :=
  blockObserve u v (affineSchedule G V)

theorem affineResponseObserve_eq_orders (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u v : Spinor) :
    affineResponseObserve G V u v = v ⬝ᵥ responseOrders G V u Finset.univ := by
  rw [affineResponseObserve,blockObserve_eq]
  have hw (c : ReverseOrder J) :
      (affineSchedule G V).map (fun h => h c) = affineWord G V c.val := by
    rw [affineSchedule,List.map_ofFn]
    exact ofFn_get_cast _ _ (gateCount G V c)
  simp_rw [hw,dotProduct_comm u,pull_dot_push,push_affineWord]
  rw [responseOrders,dotProduct_sum]
  exact Finset.sum_attach (orders (Finset.univ : Finset J))
    (fun l => v ⬝ᵥ responseWord G V u l)

/-- The externally amputated output of the single sourced inverse is
exactly the full signed Markov observation on the affine gates. -/
theorem affineResponseObserve_eq_sourcedInverse (D G : Finset J → SpinMatrix)
    (V : J → SpinMatrix) (u v : Spinor) (hDG : ∀ S, D S * G S = 1) (h₀ : D ∅ = 1) :
    affineResponseObserve G V u v =
      v ⬝ᵥ (fun i => ((sourcedKinetic D (affineSource V))⁻¹ *ᵥ sourceBoundary u) (i,Finset.univ)) := by
  rw [affineResponseObserve_eq_orders,affineSourcedInverse_eq_orders D G V u hDG h₀]

variable {X : Type*} {l : Filter X}

set_option maxHeartbeats 2000000 in
/-- The output coefficient of regulated sourced inverses converges
to the calibrated positive phase reading when the local contact gates
and propagators converge. -/
theorem sourcedOutput_tendsto_observe {D G : X → Finset J → SpinMatrix} {d g : Finset J → SpinMatrix}
    {W : X → Finset J → Finset J → SpinMatrix} (V : J → SpinMatrix) (u v : Spinor)
    (hDG : ∀ᶠ x in l, ∀ S, D x S * G x S = 1)
    (hdg : ∀ S, d S * g S = 1) (h₀ : d ∅ = 1)
    (hG : ∀ S, Tendsto (fun x => G x S) l (𝓝 (g S)))
    (hW : ∀ T S, Tendsto (fun x => W x T S) l (𝓝 (affineSource V T S))) :
    Tendsto (fun x => v ⬝ᵥ
      (fun i => ((sourcedKinetic (D x) (W x))⁻¹ *ᵥ sourceBoundary u) (i,Finset.univ))) l
      (𝓝 (affineResponseObserve g V u v)) := by
  rw [affineResponseObserve_eq_orders]
  have ht := sourcedResponse_tendsto_orders V u hDG hdg h₀ hG hW
  have hf : Continuous (fun z : SourceRegister J → ℂ =>
      v ⬝ᵥ (fun i => z (i,Finset.univ))) := by
    unfold dotProduct
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply (i,Finset.univ)))
  exact hf.continuousAt.tendsto.comp ht

end
end MarkovScattering.ParticleDiracLine
