import MarkovScattering.EdgeCuts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Successive positive time gaps give a convergent iterated integral in
each ordering of a connected multigraph. At zero external frequency, their
sum is obtained from the stochastic trace. -/

namespace MarkovScattering.EdgeJobs

open MeasureTheory
noncomputable section
variable {m : ℕ} {E V : Type*} [DecidableEq V] [Fintype E]

/-- One ordered sector with positive independent gaps, with the innermost
integral at the end of the list. The unobservable common time is omitted. -/
def gapIntegral (D : Finset V → ℂ) : List V → ℂ
  | [] => 1
  | a :: t => ∫ u : ℝ in Set.Ioi 0, Complex.exp (-D (a :: t).toFinset * u) * gapIntegral D t

theorem gapIntegral_eq (D : Finset V → ℂ) (l : List V)
    (h : ∀ T ⊆ l.toFinset, T.Nonempty → 0 < (D T).re) : gapIntegral D l = orderWeight D l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hp := h _ (Finset.Subset.refl _) (by exact ⟨a, by simp⟩)
    have hi := integral_exp_mul_complex_Ioi (a := -D (a :: t).toFinset) (by simpa using hp) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div] at hi
    rw [gapIntegral, orderWeight, integral_mul_const, hi, ih]
    intro T hT
    exact h T (hT.trans (by simp))

namespace Network
variable (G : Network m E)

/-- The Euclidean energy denominator for external frequency injected at each vertex. -/
def denominator (x : Fin m → ℝ) (S : Finset (Fin m)) : ℂ :=
  (G.cut S : ℂ) + Complex.I * (↑(∑ v ∈ S, x v) : ℂ)

@[simp] theorem denominator_re (x : Fin m → ℝ) (S : Finset (Fin m)) :
    (G.denominator x S).re = G.cut S := by simp [denominator]

@[simp] theorem denominator_univ (x : Fin m → ℝ) (hx : ∑ v, x v = 0) :
    G.denominator x Finset.univ = 0 := by simp [denominator, hx]

def timeOrderedIntegral (x : Fin m → ℝ) : ℂ :=
  ∑ l ∈ orders (Finset.univ : Finset (Fin m)), gapIntegral (G.denominator x) l.tail

theorem timeOrderedIntegral_eq (hG : G.graph.Preconnected) (hω : ∀ e, 0 < G.energy e)
    (x : Fin m → ℝ) : G.timeOrderedIntegral x = rootOrderSum (G.denominator x) Finset.univ := by
  unfold timeOrderedIntegral rootOrderSum
  apply Finset.sum_congr rfl
  intro l hl
  apply gapIntegral_eq
  intro T ht hT
  rw [denominator_re]
  apply G.cut_pos hG hω T hT
  obtain ⟨hn,_⟩ := (mem_orders Finset.univ l).mp hl
  cases l with
  | nil => exact (hT.mono ht).ne_empty rfl |>.elim
  | cons a t =>
    intro he
    have ha : a ∈ T := he ▸ Finset.mem_univ _
    exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp (ht ha))

private theorem weight_complex (l : List (Fin m)) :
    orderWeight (G.denominator (fun _ => 0)) l = ↑(orderWeight G.cut l) := by
  induction l with
  | nil => simp [orderWeight]
  | cons a t ih => simp [orderWeight, denominator, ih]

/-- At zero injected frequency the ordered integrals of the multigraph can
be measured by a genuine mean first return of the finite word chain. -/
theorem trace_eq_timeOrderedIntegral (hm : 2 ≤ m) (hG : G.graph.Preconnected) (hω : ∀ e, 0 < G.energy e) :
    (↑(wordTraceReturn (by omega) G.cut G.scale (G.positiveSlacks hm hG hω)
      (fun S _ _ => G.upper (fun e => (hω e).le) S)) : ℂ) =
      1 + (G.scale : ℂ) ^ (m-1) * G.timeOrderedIntegral (fun _ => 0) := by
  rw [G.graph_trace_return hm hG hω, G.timeOrderedIntegral_eq hG hω]
  simp only [rootOrderSum, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sum, G.weight_complex]

end Network
end
end MarkovScattering.EdgeJobs
