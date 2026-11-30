import MarkovScattering.GraphPhaseReadout
import MarkovScattering.ScalarConvolution

/-! A two-vertex graph with one or more parallel lines has one independent
loop energy per additional line. Its iterated Euclidean frequency integral
and its calibrated finite Markov observation agree at every external frequency. -/

namespace MarkovScattering.ParallelLoops
noncomputable section
open MeasureTheory ScalarBubble ScalarConvolution EdgeJobs

/-- Integrate one loop variable for each entry of the list. The final propagator
carries the difference between the external and previously integrated energies. -/
def integral (a : ℝ) : List ℝ → ℝ → ℝ
  | [], p => line a p
  | b :: bs, p => (∫ k, integral a bs k * line b (p-k)) / (2*Real.pi)

private theorem sum_pos {a : ℝ} (ha : 0 < a) {bs : List ℝ} (hb : ∀ b ∈ bs, 0 < b) :
    0 < a+bs.sum := by
  induction bs with
  | nil => simpa using ha
  | cons b bs ih =>
    have h := ih (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    have hb' := hb b List.mem_cons_self
    simp only [List.sum_cons]
    linarith

theorem integral_eq {a : ℝ} (ha : 0 < a) (bs : List ℝ) (hb : ∀ b ∈ bs, 0 < b) (p : ℝ) :
    integral a bs p = line (a+bs.sum) p := by
  induction bs generalizing p with
  | nil => simp [integral]
  | cons b bs ih =>
    have ht : ∀ c ∈ bs, 0 < c := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    simp only [integral, ih ht, List.sum_cons]
    rw [← convolution, convolution_eq (sum_pos ha ht) (hb b List.mem_cons_self)]
    ring_nf

/-- Absolute convergence of each successive momentum integral. -/
theorem integrable_stage {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (bs : List ℝ)
    (ht : ∀ c ∈ bs, 0 < c) (p : ℝ) :
    Integrable (fun k => integral a bs k * line b (p-k)) := by
  simp_rw [integral_eq ha bs ht]
  exact integrable_product (sum_pos ha ht) hb p

def graph (a : ℝ) (bs : List ℝ) : Network 2 (Fin (a::bs).length) where
  source _ := 0
  target _ := 1
  energy i := (a::bs)[i.val]

def injection (p : ℝ) : Fin 2 → ℝ := ![p,-p]

@[simp] theorem conserved (p : ℝ) : ∑ i, injection p i = 0 := by simp [injection,Fin.sum_univ_two]

private theorem cut_single (a : ℝ) (bs : List ℝ) (i : Fin 2) : (graph a bs).cut {i} = a+bs.sum := by
  have h := Fin.sum_univ_getElem (a::bs)
  fin_cases i <;> simpa [Network.cut, Network.crossing, graph] using h

private theorem complex_pair {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ((a : ℂ) + Complex.I * (p : ℂ))⁻¹ + ((a : ℂ) + Complex.I * (-(p : ℂ)))⁻¹ =
      (line a p : ℂ) := by
  have hn₁ : (a : ℂ) + Complex.I * (p : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hn₂ : (a : ℂ) + Complex.I * (-(p : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hd : (a : ℂ)^2+(p : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show a^2+p^2 ≠ 0 by positivity)
  unfold line
  push_cast
  simp only [mul_neg, ← sub_eq_add_neg] at hn₂ ⊢
  field_simp [hn₁,hn₂,hd]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Equality between an endpoint measurement and the independently defined
iterated integral, including graphs with arbitrarily many parallel lines. -/
theorem readout_eq_integral {a : ℝ} (ha : 0 < a) (bs : List ℝ) (hb : ∀ b ∈ bs, 0 < b) (p : ℝ) :
    (graph a bs).phaseReadout (injection p) = (integral a bs p : ℂ) := by
  rw [Network.phaseReadout_eq_orderSum _ (by decide : 0 < 2), integral_eq ha bs hb]
  let D := (graph a bs).denominator (injection p)
  have hs (i : Fin 2) : orderSum D {i} = ((a+bs.sum : ℝ) + Complex.I * (injection p i : ℂ))⁻¹ := by
    rw [orderSum_delete D _ (Finset.singleton_nonempty i)]
    simp [D,Network.denominator,one_div]
    rw [cut_single a bs i,Complex.ofReal_add]
  have e₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  change rootOrderSum D Finset.univ = _
  rw [rootOrderSum_delete D _ Finset.univ_nonempty, Fin.sum_univ_two, e₀, e₁, hs, hs, add_comm]
  simpa [injection] using complex_pair (sum_pos ha hb) p

/-- This complete frequency scan distinguishes two parallel bundles exactly
when their total energies differ, even if they contain different numbers of lines. -/
theorem same_readouts_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (bs ds : List ℝ)
    (hb : ∀ b ∈ bs, 0 < b) (hd : ∀ d ∈ ds, 0 < d) :
    (∀ p, (graph a bs).phaseReadout (injection p) = (graph c ds).phaseReadout (injection p)) ↔
      a+bs.sum = c+ds.sum := by
  simp_rw [readout_eq_integral ha bs hb, readout_eq_integral hc ds hd, integral_eq ha bs hb,
    integral_eq hc ds hd, Complex.ofReal_inj]
  constructor
  · intro h
    have hz := h 0
    unfold line at hz
    have h₁ := (sum_pos ha hb).ne'
    have h₂ := (sum_pos hc hd).ne'
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hz
    field_simp [h₁,h₂] at hz
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (by nlinarith [hz])
  · intro h p
    rw [h]

end
end MarkovScattering.ParallelLoops
