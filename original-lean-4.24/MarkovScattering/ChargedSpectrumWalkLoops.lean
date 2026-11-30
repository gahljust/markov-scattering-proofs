import MarkovScattering.ChargedSpectrumWalk
import MarkovScattering.ChargedSpectrumSites
import MarkovScattering.InteractionSymmetryFiniteGroup
import MarkovScattering.GraphMomentumSpanningReadout

/-! A fixed finite labelled graph carries the same walk-derived edge
propagators and shared-site conservation rule as the tree model. The loop
variables here are finite charges, not continuous spacetime momenta. -/

namespace MarkovScattering.ChargedSpectrum.Walk
open EdgeJobs GraphMomentum
open scoped BigOperators
noncomputable section

variable {G E : Type*} [AddCommGroup G] [Fintype G] [Fintype E] [DecidableEq E] {n : ℕ}

def edgeDenominator (offset scale : ℝ) (p : G → ℝ) (s : ℝ) (q : Mode G) : ℂ :=
  (((s - massSquared offset scale p q) : ℝ) : ℂ)

def walkEdgeWeights (offset scale : ℝ) (p : G → ℝ) (X : E → ℝ) (e : E) (q : Mode G) : ℂ :=
  (edgeDenominator offset scale p (X e) q)⁻¹

theorem edgeDenominator_ne_of_outside_band (offset scale : ℝ) (hs : 0 ≤ scale)
    (p : G → ℝ) (hp : p ∈ stdSimplex ℝ G) (s : ℝ)
    (hout : s < offset ∨ offset+2*scale < s) (q : Mode G) :
    edgeDenominator offset scale p s q ≠ 0 := by
  obtain ⟨hlo,hhi⟩ := mass_in_interval offset hs hp q
  apply Complex.ofReal_ne_zero.mpr
  rcases hout with h | h
  · exact (sub_neg.mpr (h.trans_le hlo)).ne
  · exact (sub_pos.mpr (hhi.trans_lt h)).ne'

variable [DecidableEq (Mode G)]

/-- The actual calibrated positive phase-chain network readout, with every
edge weight determined by the same observed translation walk. -/
def walkNetworkReadout (N : Network (n+1) E) (offset scale : ℝ) (p : G → ℝ)
    (X : E → ℝ) (x : Fin (n+1) → Mode G) : ℂ :=
  labelledReadout (fun e => incidence (N.source e) (N.target e))
    (walkEdgeWeights offset scale p X) x

/-- Each free chord contributes exactly one independent charge. All other
charges are the routing solution in the given external sector. -/
theorem walkNetworkReadout_loops (N : Network (n+1) E) (hN : N.graph.Preconnected)
    (offset scale : ℝ) (p : G → ℝ) (X : E → ℝ)
    (x : Fin (n+1) → Mode G) (hx : ∑ v, x v = 0) :
    let T := spanningTree N hN
    Fintype.card T.Chord = Fintype.card E - n ∧
      walkNetworkReadout N offset scale p X x =
        ∑ r : T.Chord → Mode G, ∏ e, walkEdgeWeights offset scale p X e (T.restoreFlow x r e) :=
  connected_network_readout_by_chords hN x hx (walkEdgeWeights offset scale p X)

theorem walkNetworkReadout_zero_if_unbalanced (N : Network (n+1) E)
    (offset scale : ℝ) (p : G → ℝ) (X : E → ℝ)
    (x : Fin (n+1) → Mode G) (hx : ∑ v, x v ≠ 0) :
    walkNetworkReadout N offset scale p X x = 0 := by
  unfold walkNetworkReadout
  rw [labelledReadout_eq, flowSum]
  apply Finset.sum_eq_zero
  intro q _
  have hn : incidenceDivergence N.source N.target q ≠ x := by
    intro h
    exact hx (h ▸ incidenceDivergence_balanced N.source N.target q)
  exact if_neg hn

/-- A site is the evaluation character on the observable charge group. -/
def evaluationSite (g : G) : AddChar (Mode G) ℂ where
  toFun q := q g
  map_zero_eq_one' := by simp
  map_add_eq_mul' q r := by simp

def sitePhase (s : Fin (n+1) → G) (x : Fin (n+1) → Mode G) : ℂ :=
  vertexWave (fun v => evaluationSite (s v)) x

omit [Fintype G] [DecidableEq (Mode G)] in
theorem sitePhase_incidence (s : Fin (n+1) → G) (u v : Fin (n+1)) (q : Mode G) :
    sitePhase s (incidence u v q) = q (s v - s u) := by
  unfold sitePhase
  rw [vertexWave_edge, AddChar.map_sub_eq_div]
  rfl

private theorem phase_finset_sum {B I : Type*} [AddCommGroup B] (χ : AddChar B ℂ)
    (S : Finset I) (f : I → B) : χ (∑ i ∈ S, f i) = ∏ i ∈ S, χ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

private theorem sitePhase_orthogonality (x : Fin (n+1) → Mode G) :
    (∑ s : Fin (n+1) → G, sitePhase s x) =
      if x = 0 then (Fintype.card (Fin (n+1) → G) : ℂ) else 0 := by
  classical
  change (∑ s : Fin (n+1) → G, ∏ v, x v (s v)) = _
  rw [← Fintype.prod_sum]
  simp only [AddChar.sum_eq_ite]
  by_cases h : x = 0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨v,hv⟩ : ∃ v, x v ≠ 0 := by
      by_contra! hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

def spectralEdge (offset scale : ℝ) (p : G → ℝ) (s : ℝ) (u v : G) : ℂ :=
  ∑ q : Mode G, (edgeDenominator offset scale p s q)⁻¹ * q (v-u)

/-- Independent uniform site choices, one at each vertex, with the same
site shared by every incident edge and by the external character. -/
def siteContraction (N : Network (n+1) E) (offset scale : ℝ) (p : G → ℝ)
    (X : E → ℝ) (x : Fin (n+1) → Mode G) : ℂ :=
  (Fintype.card (Fin (n+1) → G) : ℂ)⁻¹ *
    ∑ s : Fin (n+1) → G,
      (∏ e, spectralEdge offset scale p (X e) (s (N.source e)) (s (N.target e))) *
      sitePhase s (-x)


omit [DecidableEq E] [DecidableEq (Mode G)] in
/-- The site-space projection is itself an actual positive first-hit
measurement on the finite collection of independent vertex assignments. -/
theorem siteContraction_eq_measuredExpectation [DecidableEq G]
    (N : Network (n+1) E) (offset scale : ℝ) (p : G → ℝ)
    (X : E → ℝ) (x : Fin (n+1) → Mode G) :
    siteContraction N offset scale p X x =
      InteractionSymmetry.FiniteGroup.measuredExpectation (0 : Fin (n+1) → G)
        (fun s => (∏ e, spectralEdge offset scale p (X e) (s (N.source e)) (s (N.target e))) *
          sitePhase s (-x)) := by
  rw [InteractionSymmetry.FiniteGroup.measuredExpectation_eq]
  rfl

/-- Site contraction and the positive phase-chain endpoint readout agree
exactly. The shared-site averaging enforces the conservation laws. -/
theorem siteContraction_eq_readout (N : Network (n+1) E) (offset scale : ℝ) (p : G → ℝ)
    (X : E → ℝ) (x : Fin (n+1) → Mode G) :
    siteContraction N offset scale p X x = walkNetworkReadout N offset scale p X x := by
  classical
  unfold siteContraction walkNetworkReadout spectralEdge
  rw [labelledReadout_eq, flowSum]
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [walkEdgeWeights]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have he (s : Fin (n+1) → G) :
      (∏ e, (edgeDenominator offset scale p (X e) (q e))⁻¹ *
        q e (s (N.target e) - s (N.source e))) * sitePhase s (-x) =
      (∏ e, (edgeDenominator offset scale p (X e) (q e))⁻¹) *
        sitePhase s ((∑ e, incidence (N.source e) (N.target e) (q e)) - x) := by
    rw [Finset.prod_mul_distrib]
    simp_rw [← sitePhase_incidence]
    unfold sitePhase
    rw [← phase_finset_sum, mul_assoc, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  simp_rw [he]
  rw [← Finset.mul_sum, sitePhase_orthogonality]
  by_cases hq : (∑ e, incidence (N.source e) (N.target e) (q e)) = x
  · simp only [hq, sub_self, if_true]
    field_simp
  · simp only [sub_eq_zero, hq, if_false, mul_zero]

/-- Both site projection and the finite calibrated readout reduce to the
same finite loop sum for every supplied connected oriented network. -/
theorem siteContraction_loops (N : Network (n+1) E) (hN : N.graph.Preconnected)
    (offset scale : ℝ) (p : G → ℝ) (X : E → ℝ)
    (x : Fin (n+1) → Mode G) (hx : ∑ v, x v = 0) :
    let T := spanningTree N hN
    Fintype.card T.Chord = Fintype.card E - n ∧
      siteContraction N offset scale p X x =
        ∑ r : T.Chord → Mode G, ∏ e, walkEdgeWeights offset scale p X e (T.restoreFlow x r e) := by
  rw [siteContraction_eq_readout]
  exact walkNetworkReadout_loops N hN offset scale p X x hx

/-- If all edge virtualities are above the certified entire mass band,
every routed term is strictly positive in every balanced sector. -/
theorem walkNetworkReadout_pos_above_band (N : Network (n+1) E) (hN : N.graph.Preconnected)
    (offset scale : ℝ) (hs : 0 ≤ scale) (p : G → ℝ) (hp : p ∈ stdSimplex ℝ G)
    (X : E → ℝ) (hX : ∀ e, offset+2*scale < X e)
    (x : Fin (n+1) → Mode G) (hx : ∑ v, x v = 0) :
    0 < (walkNetworkReadout N offset scale p X x).re := by
  let T := spanningTree N hN
  obtain ⟨_,hloop⟩ := walkNetworkReadout_loops N hN offset scale p X x hx
  rw [hloop]
  have he (r : T.Chord → Mode G) :
      (∏ e, walkEdgeWeights offset scale p X e (T.restoreFlow x r e)) =
      ((∏ e, (X e - massSquared offset scale p (T.restoreFlow x r e))⁻¹ : ℝ) : ℂ) := by
    simp only [walkEdgeWeights, edgeDenominator, Complex.ofReal_prod, Complex.ofReal_inv]
  change 0 < (∑ r : T.Chord → Mode G,
    ∏ e, walkEdgeWeights offset scale p X e (T.restoreFlow x r e)).re
  simp_rw [he]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  apply Finset.sum_pos
  · intro r _
    apply Finset.prod_pos
    intro e _
    exact inv_pos.mpr (sub_pos.mpr ((mass_in_interval offset hs hp _).2.trans_lt (hX e)))
  · exact ⟨0,Finset.mem_univ 0⟩


section SiteInverse

open Matrix
variable [DecidableEq G]

def translationMatrix (p : G → ℝ) : Matrix G G ℂ :=
  fun x y => (kernel p x y : ℂ)

private def siteSynthesis (G : Type*) [AddCommGroup G] : Matrix G (Mode G) ℂ :=
  fun x q => q x

private def siteAnalysis (G : Type*) [AddCommGroup G] [Fintype G] : Matrix (Mode G) G ℂ :=
  fun q x => (Fintype.card G : ℂ)⁻¹ * q (-x)

omit [DecidableEq (Mode G)] in
private theorem siteSynthesis_analysis :
    siteSynthesis G * siteAnalysis G = (1 : Matrix G G ℂ) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h (q : Mode G) : siteSynthesis G x q * siteAnalysis G q y =
      (Fintype.card G : ℂ)⁻¹ * q (x-y) := by
    simp only [siteSynthesis, siteAnalysis, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  by_cases he : x=y
  · simp [he, Fintype.card_ne_zero]
  · simp [sub_eq_zero, he]

private theorem kinetic_mul_siteSynthesis (p : G → ℝ) (heven : ∀ x, p (-x) = p x)
    (offset scale s : ℝ) :
    Sites.kinetic (translationMatrix p) offset scale s * siteSynthesis G =
      siteSynthesis G * Matrix.diagonal (edgeDenominator offset scale p s) := by
  unfold Sites.kinetic
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  ext x q
  rw [Matrix.mul_diagonal]
  change (((s-offset-scale : ℝ) : ℂ) * q x +
    (scale : ℂ) * ∑ y, (kernel p x y : ℂ) * q y) =
      q x * edgeDenominator offset scale p s q
  rw [mode_eigenvalue, ← gain_real_of_even heven q]
  simp only [edgeDenominator, massSquared, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_one]
  ring

def siteFourierGreen (p : G → ℝ) (offset scale s : ℝ) : Matrix G G ℂ :=
  siteSynthesis G * Matrix.diagonal (fun q => (edgeDenominator offset scale p s q)⁻¹) * siteAnalysis G

/-- The edge propagator is the inverse of the actual site kinetic matrix
whenever the walk is symmetric and the virtuality avoids all mode poles. -/
theorem translation_kinetic_inverse (p : G → ℝ) (heven : ∀ x, p (-x) = p x)
    (offset scale s : ℝ) (hs : ∀ q, edgeDenominator offset scale p s q ≠ 0) :
    (Sites.kinetic (translationMatrix p) offset scale s)⁻¹ = siteFourierGreen p offset scale s := by
  apply Matrix.inv_eq_right_inv
  let A := siteSynthesis G
  let B := siteAnalysis G
  let D := Matrix.diagonal (edgeDenominator offset scale p s)
  let Di := Matrix.diagonal (fun q => (edgeDenominator offset scale p s q)⁻¹)
  let K := Sites.kinetic (translationMatrix p) offset scale s
  have hd : D * Di = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hs _), Matrix.diagonal_one]
  change K * (A * Di * B) = 1
  calc
    _ = (K*A) * Di * B := by simp only [Matrix.mul_assoc]
    _ = (A*D) * Di * B := by rw [kinetic_mul_siteSynthesis p heven]
    _ = A * (D*Di) * B := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hd, Matrix.mul_one, siteSynthesis_analysis]

/-- The orientation in the site formula reads the inverse edge kernel at
(target, source), with the explicit factor equal to the number of sites. -/
theorem spectralEdge_eq_site_inverse (p : G → ℝ) (heven : ∀ x, p (-x) = p x)
    (offset scale s : ℝ) (hs : ∀ q, edgeDenominator offset scale p s q ≠ 0) (u v : G) :
    spectralEdge offset scale p s u v =
      (Fintype.card G : ℂ) * ((Sites.kinetic (translationMatrix p) offset scale s)⁻¹) v u := by
  rw [translation_kinetic_inverse p heven offset scale s hs]
  unfold siteFourierGreen spectralEdge
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.mul_diagonal]
  simp only [siteSynthesis, siteAnalysis, sub_eq_add_neg, AddChar.map_add_eq_mul]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard, hs q]

omit [DecidableEq E] in
/-- Inside the finite site expectation each edge factor is therefore the
actual kinetic resolvent, with no independently supplied propagator. -/
theorem siteContraction_as_kinetic_resolvents (N : Network (n+1) E)
    (offset scale : ℝ) (p : G → ℝ) (heven : ∀ x, p (-x) = p x)
    (X : E → ℝ) (hX : ∀ e q, edgeDenominator offset scale p (X e) q ≠ 0)
    (x : Fin (n+1) → Mode G) :
    siteContraction N offset scale p X x =
      InteractionSymmetry.FiniteGroup.measuredExpectation (0 : Fin (n+1) → G)
        (fun s => (∏ e, (Fintype.card G : ℂ) *
          ((Sites.kinetic (translationMatrix p) offset scale (X e))⁻¹)
            (s (N.target e)) (s (N.source e))) * sitePhase s (-x)) := by
  rw [siteContraction_eq_measuredExpectation]
  simp_rw [spectralEdge_eq_site_inverse p heven _ _ _ (hX _)]

end SiteInverse

end
end MarkovScattering.ChargedSpectrum.Walk
