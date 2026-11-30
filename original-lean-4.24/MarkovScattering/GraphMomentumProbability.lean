import MarkovScattering.GraphMomentumInverse

/-! For positive normalized line weights the finite graph sum itself is an
ordinary endpoint probability without phase or scale calibration. -/

namespace MarkovScattering.GraphMomentum
noncomputable section
variable {H B : Type*} [Fintype H] [Fintype B] [AddCommGroup B] [DecidableEq B] {n : ℕ}

def endpoint : List (B → B → ℝ) → B → B → ℝ
  | [], s, x => if s=x then 1 else 0
  | P :: ps, s, x => ∑ t, P s t * endpoint ps t x

omit [AddCommGroup B] in
theorem endpoint_stochastic (ps : List (B → B → ℝ))
    (h : ∀ P ∈ ps, P ∈ ZeroOneHull.rowStochastic B B) :
    endpoint ps ∈ ZeroOneHull.rowStochastic B B := by
  induction ps with
  | nil => exact ⟨fun s x => by simp [endpoint]; split <;> norm_num, fun s => by simp [endpoint]⟩
  | cons P ps ih =>
    have hP := h P List.mem_cons_self
    have hps := ih (fun A hA => h A (List.mem_cons_of_mem _ hA))
    constructor
    · intro s x
      exact Finset.sum_nonneg (fun t _ => mul_nonneg (hP.1 s t) (hps.1 t x))
    · intro s
      simp only [endpoint]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,hps.2,mul_one,hP.2]

theorem edge_stochastic (d : H → B) (w : H → ℝ) (hw : w ∈ stdSimplex ℝ H) :
    transfer d w ∈ ZeroOneHull.rowStochastic B B := by
  constructor
  · intro s t
    apply Finset.sum_nonneg
    intro q _
    split <;> first | exact hw.1 _ | exact le_rfl
  · intro s
    exact (transfer_row d w s).trans hw.2

omit [AddCommGroup B] in
private theorem endpoint_complex (ps : List (B → B → ℝ)) (s x : B) :
    (endpoint ps s x : ℂ) =
      FourPhase.applyWord (fun t => if t=x then 1 else 0)
        (ps.map (fun P b c => (P b c : ℂ))) s := by
  induction ps generalizing s with
  | nil => simp [endpoint,FourPhase.applyWord,apply_ite]
  | cons P ps ih => simp [endpoint,FourPhase.applyWord,FourPhase.act,ih]

/-- The entire external momentum distribution is the law of a finite positive
walk whenever the edge factors are probability distributions. -/
theorem endpoint_eq_flowSum (d : Fin n → H → B) (w : Fin n → H → ℝ) (x : B) :
    (endpoint (List.ofFn (fun i => transfer (d i) (w i))) 0 x : ℂ) =
      flowSum d (fun i q => (w i q : ℂ)) x := by
  rw [endpoint_complex,List.map_ofFn]
  have hm : (fun (i : Fin n) (b c : B) => (transfer (R := ℝ) (d i) (w i) b c : ℂ)) =
      (fun i => transfer (d i) (fun q => (w i q : ℂ))) := by
    funext i b c
    simp [transfer,apply_ite]
  change FourPhase.applyWord _ (List.ofFn (fun (i : Fin n) (b c : B) => (transfer (R := ℝ) (d i) (w i) b c : ℂ))) 0 = _
  rw [hm]
  change FourPhase.applyWord _ (steps _ _) 0 = _
  rw [apply_steps]
  simp [flowSum,mul_ite]

theorem endpoint_law (d : Fin n → H → B) (w : Fin n → H → ℝ) (hw : ∀ i, w i ∈ stdSimplex ℝ H) :
    endpoint (List.ofFn (fun i => transfer (d i) (w i))) ∈ ZeroOneHull.rowStochastic B B := by
  apply endpoint_stochastic
  intro P hP
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
  exact edge_stochastic (d i) (w i) (hw i)

end
end MarkovScattering.GraphMomentum
