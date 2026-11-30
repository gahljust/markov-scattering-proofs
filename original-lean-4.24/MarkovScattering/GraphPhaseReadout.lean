import MarkovScattering.GraphLaplace
import MarkovScattering.RegulatedPlanar

/-! A fixed stochastic measurement of the ordered energy integral for each finite
connected multigraph. The supplied cut energies and external frequencies set the
transition probabilities. The endpoint takes four possible phases or zero. -/

namespace MarkovScattering.EdgeJobs.Network

noncomputable section
variable {m : ℕ} {E : Type*} [Fintype E] (G : Network m E)

/-- Read the endpoint after one deletion per vertex and restore the known step scale. -/
def phaseReadout (x : Fin m → ℝ) : ℂ :=
  let A := RegulatedPlanar.deletion (G.denominator x)
  (FourPhase.scale A : ℂ) ^ m *
    FourPhase.observeWord (FourPhase.lift RegulatedPlanar.terminal)
      (List.replicate m A) (Finset.univ, 0)

theorem phaseReadout_eq_orderSum (hm : 0 < m) (x : Fin m → ℝ) :
    G.phaseReadout x = rootOrderSum (G.denominator x) Finset.univ := by
  unfold phaseReadout
  simp only [FourPhase.observe_word, List.map_replicate, List.prod_replicate,
    RegulatedPlanar.deletion_root hm]
  have hn : (FourPhase.scale (RegulatedPlanar.deletion (G.denominator x)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (FourPhase.scale_pos _).ne'
  simp only [FourPhase.phase, Matrix.cons_val_zero, one_mul, mul_div_cancel₀ _ (pow_ne_zero m hn)]

/-- This holds at every real external frequency. Each sector integral converges
because the energy crossing every nontrivial cut is strictly positive. -/
theorem phaseReadout_eq_integral (hm : 0 < m) (hG : G.graph.Preconnected)
    (hω : ∀ e, 0 < G.energy e) (x : Fin m → ℝ) :
    G.phaseReadout x = G.timeOrderedIntegral x := by
  rw [G.phaseReadout_eq_orderSum hm, G.timeOrderedIntegral_eq hG hω]

end
end MarkovScattering.EdgeJobs.Network
