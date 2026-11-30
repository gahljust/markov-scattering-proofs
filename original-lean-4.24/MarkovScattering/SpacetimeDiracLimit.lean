import MarkovScattering.SpacetimeReflectionCycle
import MarkovScattering.SpacetimeCycleScaling
import Mathlib.Data.Real.Sqrt

/-!
# Dirac limit of the reflected biased cycles

For the even cycle with m cells, choose an actual finite character near the
middle of the Bloch spectrum. Under the weak tilt beta/n, and with amplitudes
multiplied by the number n of sites, each fixed-mode block converges to the
matching 1+1 Dirac symbol. Both n divisible by four and n congruent to two
modulo four are included. The latter modes have half-integer momentum.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open Filter Topology

/-- Off-diagonal Hermitian symbol with real component a and imaginary component b. -/
def reflectionSymbol (a b : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (((a : ℂ) + b * Complex.I) * z.2, ((a : ℂ) - b * Complex.I) * z.1)

def diracSymbol (β p : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := reflectionSymbol (-p) β z

def reflectionCells (offset N : ℕ) : ℕ := 2 * (N + 1) + offset

def reflectionSites (offset N : ℕ) : ℕ := 2 * reflectionCells offset N

def reflectionNearMode (N : ℕ) (k : ℤ) : ℤ := (N : ℤ) + 1 + k

def reflectionMomentum (offset : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * ((k : ℝ) - (offset : ℝ) / 2)

private theorem reflectionCells_pos (offset N : ℕ) : 0 < reflectionCells offset N := by
  unfold reflectionCells
  omega

private theorem reflectionSites_pos (offset N : ℕ) : (0 : ℝ) < reflectionSites offset N := by
  exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (reflectionCells_pos offset N)

private theorem reflectionNearHalfAngle (offset N : ℕ) (k : ℤ) :
    reflectionHalfAngle (reflectionCells offset N) (reflectionNearMode N k) =
      Real.pi / 2 + reflectionMomentum offset k / (reflectionSites offset N : ℝ) := by
  have hm : (0 : ℝ) < reflectionCells offset N := by
    exact_mod_cast reflectionCells_pos offset N
  unfold reflectionHalfAngle reflectionNearMode reflectionMomentum reflectionSites
  push_cast
  field_simp [hm.ne']
  unfold reflectionCells
  push_cast
  ring

private theorem reflectionPhase_middle (t : ℝ) :
    reflectionPhase (Real.pi / 2 + t) = (-Real.sin t : ℝ) + (Real.cos t : ℂ) * Complex.I ∧
    reflectionPhase (-(Real.pi / 2 + t)) = (-Real.sin t : ℝ) - (Real.cos t : ℂ) * Complex.I := by
  constructor
  · simp only [reflectionPhase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
      zero_sub, add_zero]
  · simp only [reflectionPhase, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_mul, one_mul, zero_sub, add_zero]
    ring

/-- Near the middle of the exact Bloch spectrum, the block is a Dirac symbol
with sine and hyperbolic-tangent lattice dispersion. -/
theorem reflectionFourierBlock_middle (η t : ℝ) (z : ℂ × ℂ) :
    reflectionFourierBlock η (Real.pi / 2 + t) z =
      reflectionSymbol (-Real.sin t) (Real.tanh η * Real.cos t) z := by
  obtain ⟨hphase, hphase'⟩ := reflectionPhase_middle t
  have hsum : (cycleForward η : ℂ) + (cycleBackward η : ℂ) = 1 := by
    exact_mod_cast cycleForward_add_backward η
  have hdiff : (cycleForward η : ℂ) - (cycleBackward η : ℂ) = (Real.tanh η : ℂ) := by
    exact_mod_cast cycleForward_sub_backward η
  unfold reflectionFourierBlock reflectionSymbol
  rw [hphase, hphase']
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  apply Prod.ext
  · change (_ + _) * z.2 = (_ + _) * z.2
    apply congrArg (fun x : ℂ => x * z.2)
    linear_combination -(Real.sin t : ℂ) * hsum + (Real.cos t : ℂ) * Complex.I * hdiff
  · change (_ + _) * z.1 = (_ - _) * z.1
    apply congrArg (fun x : ℂ => x * z.1)
    linear_combination -(Real.sin t : ℂ) * hsum - (Real.cos t : ℂ) * Complex.I * hdiff

/-- Real component of the scaled finite block. -/
def reflectionWeakReal (offset : ℕ) (k : ℤ) (N : ℕ) : ℝ :=
  let n := (reflectionSites offset N : ℝ)
  Neg.neg (n * Real.sin (reflectionMomentum offset k / n))

/-- Imaginary component of the scaled finite block. -/
def reflectionWeakImag (offset : ℕ) (β : ℝ) (k : ℤ) (N : ℕ) : ℝ :=
  let n := (reflectionSites offset N : ℝ)
  n * Real.tanh (β / n) * Real.cos (reflectionMomentum offset k / n)

private def cellScale (a : ℂ) (z : ℂ × ℂ) : ℂ × ℂ := (a * z.1, a * z.2)

/-- A finite reflected operator block with n sites and weak bias beta/n. -/
def reflectionScaledBlock (offset : ℕ) (β : ℝ) (k : ℤ) (N : ℕ) (z : ℂ × ℂ) :
    ℂ × ℂ :=
  cellScale (reflectionSites offset N : ℂ)
    (reflectionFourierBlock (β / (reflectionSites offset N : ℝ))
      (reflectionHalfAngle (reflectionCells offset N) (reflectionNearMode N k)) z)

theorem reflectionScaledBlock_eq (offset : ℕ) (β : ℝ) (k : ℤ) (N : ℕ) (z : ℂ × ℂ) :
    reflectionScaledBlock offset β k N z =
      reflectionSymbol (reflectionWeakReal offset k N) (reflectionWeakImag offset β k N) z := by
  rw [reflectionScaledBlock, reflectionNearHalfAngle, reflectionFourierBlock_middle]
  apply Prod.ext <;>
    simp only [cellScale, reflectionSymbol, reflectionWeakReal, reflectionWeakImag,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast] <;> ring

private theorem reflectionSites_tendsto (offset : ℕ) :
    Tendsto (fun N => (reflectionSites offset N : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro N
  exact_mod_cast (show N ≤ reflectionSites offset N by
    unfold reflectionSites reflectionCells
    omega)

private theorem reflectionSites_inv_tendsto (offset : ℕ) :
    Tendsto (fun N => (reflectionSites offset N : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (reflectionSites_tendsto offset)

theorem reflectionWeakReal_tendsto (offset : ℕ) (k : ℤ) :
    Tendsto (reflectionWeakReal offset k) atTop (𝓝 (-reflectionMomentum offset k)) := by
  exact (cycleSites_mul_sin_tendsto (reflectionSites_tendsto offset)
    (reflectionSites_pos offset) (reflectionMomentum offset k)).neg

theorem reflectionWeakImag_tendsto (offset : ℕ) (β : ℝ) (k : ℤ) :
    Tendsto (reflectionWeakImag offset β k) atTop (𝓝 β) := by
  have hv := cycleSites_mul_tanh_tendsto (reflectionSites_tendsto offset)
    (reflectionSites_pos offset) β
  have hangle :
      Tendsto (fun N => reflectionMomentum offset k * (reflectionSites offset N : ℝ)⁻¹)
        atTop (𝓝 (reflectionMomentum offset k * 0)) :=
    tendsto_const_nhds.mul (reflectionSites_inv_tendsto offset)
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp hangle
  simpa only [reflectionWeakImag, Function.comp_apply, div_eq_mul_inv, mul_zero, Real.cos_zero,
    mul_one] using hv.mul hcos

/-- The reflected cycle block converges at each fixed allowed momentum to the
1+1 Dirac symbol. Offset zero is the periodic sector and offset one the
antiperiodic sector. -/
theorem reflectionScaledBlock_tendsto (offset : ℕ) (β : ℝ) (k : ℤ) (z : ℂ × ℂ) :
    Tendsto (fun N => reflectionScaledBlock offset β k N z) atTop
      (𝓝 (diracSymbol β (reflectionMomentum offset k) z)) := by
  have ha := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (reflectionWeakReal_tendsto offset k)
  have hb := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (reflectionWeakImag_tendsto offset β k)
  have hbi := hb.mul (tendsto_const_nhds (x := Complex.I))
  have h1 := (ha.add hbi).mul (tendsto_const_nhds (x := z.2))
  have h2 := (ha.sub hbi).mul (tendsto_const_nhds (x := z.1))
  simpa only [reflectionScaledBlock_eq, reflectionSymbol, diracSymbol, Function.comp_apply] using
    h1.prodMk_nhds h2

def reflectionWeakLevel (offset : ℕ) (β : ℝ) (k : ℤ) (N : ℕ) : ℝ :=
  Real.sqrt ((reflectionWeakReal offset k N) ^ 2 + (reflectionWeakImag offset β k N) ^ 2)

/-- The positive scaled spectral level converges to the Dirac mass-shell energy. -/
theorem reflectionWeakLevel_tendsto (offset : ℕ) (β : ℝ) (k : ℤ) :
    Tendsto (reflectionWeakLevel offset β k) atTop
      (𝓝 (Real.sqrt (β ^ 2 + reflectionMomentum offset k ^ 2))) := by
  have ha := (reflectionWeakReal_tendsto offset k).pow 2
  have hb := (reflectionWeakImag_tendsto offset β k).pow 2
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (ha.add hb)
  change Tendsto (reflectionWeakLevel offset β k) atTop
    (𝓝 (Real.sqrt ((-reflectionMomentum offset k) ^ 2 + β ^ 2))) at h
  rwa [neg_sq, add_comm (reflectionMomentum offset k ^ 2)] at h

private theorem reflectionSymbol_eigenvector {a b energy : ℝ}
    (henergy : energy ^ 2 = a ^ 2 + b ^ 2) :
    ∃ z : ℂ × ℂ, z ≠ 0 ∧ reflectionSymbol a b z = cellScale (energy : ℂ) z := by
  let w : ℂ := (a : ℂ) + b * Complex.I
  by_cases hw : w = 0
  · have ha : a = 0 := by
      simpa [w, Complex.add_re, Complex.mul_re] using congrArg Complex.re hw
    have hb : b = 0 := by
      simpa [w, Complex.add_im, Complex.mul_im] using congrArg Complex.im hw
    have he : energy = 0 := by
      rw [ha, hb] at henergy
      nlinarith only [henergy]
    exact ⟨(1, 0), by simp, by simp [reflectionSymbol, cellScale, ha, hb, he]⟩
  · refine ⟨(w, energy), ?_, ?_⟩
    · intro h
      exact hw (congrArg Prod.fst h)
    · have h : (energy : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by exact_mod_cast henergy
      apply Prod.ext
      · simp only [reflectionSymbol, cellScale, w]
        ring
      · simp only [reflectionSymbol, cellScale, w]
        linear_combination -h - (b : ℂ) ^ 2 * Complex.I_sq

private theorem reflectionCellWave_scale (m : ℕ) [NeZero m] (ell : ℤ)
    (a : ℂ) (z : ℂ × ℂ) (j : ZMod m) :
    reflectionCellWave m ell (cellScale a z) j = cellScale a (reflectionCellWave m ell z j) := by
  apply Prod.ext <;> simp only [reflectionCellWave, cellScale] <;> ring

/-- Both exact spectral branches are realized by nonzero waves of the finite
cycle at every size, including the degenerate zero mode. -/
theorem reflectionCycle_scaledEigenpair (offset N : ℕ) (β : ℝ) (k : ℤ) (positive : Bool) :
    let m := reflectionCells offset N
    let n := reflectionSites offset N
    let energy := if positive then reflectionWeakLevel offset β k N else
      -reflectionWeakLevel offset β k N
    ∃ f : CellObservable m, f 0 ≠ 0 ∧ ∀ j,
      (n : ℂ) • cycleReflection m (β / (n : ℝ)) f j = (energy : ℂ) • f j := by
  dsimp only
  let m := reflectionCells offset N
  let n := reflectionSites offset N
  let ell := reflectionNearMode N k
  let energy := if positive then reflectionWeakLevel offset β k N else
    -reflectionWeakLevel offset β k N
  letI : NeZero m := ⟨(reflectionCells_pos offset N).ne'⟩
  have hsquare :
      energy ^ 2 = (reflectionWeakReal offset k N) ^ 2 + (reflectionWeakImag offset β k N) ^ 2 := by
    cases positive <;> simp [energy, reflectionWeakLevel, Real.sq_sqrt (by positivity : 0 ≤
      (reflectionWeakReal offset k N) ^ 2 + (reflectionWeakImag offset β k N) ^ 2)]
  obtain ⟨z, hz, hsymbol⟩ := reflectionSymbol_eigenvector hsquare
  refine ⟨reflectionCellWave m ell z, reflectionCellWave_zero_nonzero ell z hz, ?_⟩
  intro j
  change cellScale (n : ℂ) (cycleReflection m (β / (n : ℝ)) (reflectionCellWave m ell z) j) =
    cellScale (energy : ℂ) (reflectionCellWave m ell z j)
  rw [cycleReflection_on_wave, ← reflectionCellWave_scale, ← reflectionCellWave_scale]
  change reflectionCellWave m ell (reflectionScaledBlock offset β k N z) j = _
  rw [reflectionScaledBlock_eq, hsymbol]

/-- The negative finite-cycle spectral branch converges to the negative Dirac energy. -/
theorem reflectionWeakLevel_neg_tendsto (offset : ℕ) (β : ℝ) (k : ℤ) :
    Tendsto (fun N => -reflectionWeakLevel offset β k N) atTop
      (𝓝 (-Real.sqrt (β ^ 2 + reflectionMomentum offset k ^ 2))) :=
  (reflectionWeakLevel_tendsto offset β k).neg

private theorem reflectionReadCells_scale (m : ℕ) (a : ℂ) (g : CellObservable m)
    (x : ZMod (2 * m)) :
    reflectionReadCells m (fun j => cellScale a (g j)) x = a * reflectionReadCells m g x := by
  unfold reflectionReadCells
  split <;> rfl

/-- The two convergent spectral levels are genuine eigenvalues after scaling
the reflected Markov operator on the original n-site ring. -/
theorem reflectedRingOperator_scaledEigenpair (offset N : ℕ)
    (β : ℝ) (k : ℤ) (positive : Bool) :
    let m := reflectionCells offset N
    let n := reflectionSites offset N
    let energy := if positive then reflectionWeakLevel offset β k N else
      -reflectionWeakLevel offset β k N
    ∃ f : ZMod n → ℂ, f ≠ 0 ∧ ∀ x,
      (n : ℂ) * reflectedRingOperator m (β / (n : ℝ)) f x = (energy : ℂ) * f x := by
  dsimp only
  let m := reflectionCells offset N
  let n := reflectionSites offset N
  let energy := if positive then reflectionWeakLevel offset β k N else
    -reflectionWeakLevel offset β k N
  letI : NeZero m := ⟨(reflectionCells_pos offset N).ne'⟩
  obtain ⟨g, hg, h⟩ := reflectionCycle_scaledEigenpair offset N β k positive
  let f : ZMod n → ℂ := reflectionReadCells m g
  have hpull : reflectionPullCells m f = g := reflectionPullCells_readCells m g
  refine ⟨f, ?_, ?_⟩
  · intro hf
    rw [hf] at hpull
    have hzero := congrFun hpull 0
    exact hg hzero.symm
  · intro x
    change (n : ℂ) * reflectedRingOperator m (β / (n : ℝ)) f x = (energy : ℂ) * f x
    unfold reflectedRingOperator
    rw [hpull]
    change (n : ℂ) * reflectionReadCells m (cycleReflection m (β / (n : ℝ)) g) x =
      (energy : ℂ) * reflectionReadCells m g x
    rw [← reflectionReadCells_scale, ← reflectionReadCells_scale]
    have hh : (fun j => cellScale (n : ℂ) (cycleReflection m (β / (n : ℝ)) g j)) =
        fun j => cellScale (energy : ℂ) (g j) := funext h
    rw [hh]

/-- For either sign the rescaled ring eigenvalues converge to a real Dirac
mass shell, with periodic or antiperiodic momentum according to the parity
of the number of cells. -/
theorem reflectedRingOperator_diracMassShell (offset : ℕ) (β : ℝ)
    (k : ℤ) (positive : Bool) :
    ∃ level : ℕ → ℝ, ∃ energy : ℝ,
      Tendsto level atTop (𝓝 energy) ∧ energy ^ 2 - reflectionMomentum offset k ^ 2 = β ^ 2 ∧
      ∀ N, ∃ f : ZMod (reflectionSites offset N) → ℂ, f ≠ 0 ∧ ∀ x,
        (reflectionSites offset N : ℂ) *
            reflectedRingOperator (reflectionCells offset N)
              (β / (reflectionSites offset N : ℝ)) f x =
          (level N : ℂ) * f x := by
  let energy := Real.sqrt (β ^ 2 + reflectionMomentum offset k ^ 2)
  have henergy : energy ^ 2 = β ^ 2 + reflectionMomentum offset k ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨fun N => if positive then reflectionWeakLevel offset β k N else
    -reflectionWeakLevel offset β k N, if positive then energy else -energy, ?_, ?_, ?_⟩
  · cases positive
    · exact reflectionWeakLevel_neg_tendsto offset β k
    · exact reflectionWeakLevel_tendsto offset β k
  · cases positive <;> simp [henergy]
  · intro N
    exact reflectedRingOperator_scaledEigenpair offset N β k positive

/-- The invariant mass of the limiting shell is the absolute half-affinity of
the finite parent cycle, a quantity preserved by uniform decimation. -/
theorem reflectionLimitingSquare_eq_affinity (offset N : ℕ) (β : ℝ)
    (k : ℤ) (x : ZMod (reflectionSites offset N)) :
    Real.sqrt (β ^ 2 + reflectionMomentum offset k ^ 2) ^ 2 -
      reflectionMomentum offset k ^ 2 =
      (cycleLogAffinity (reflectionSites offset N) (β / (reflectionSites offset N : ℝ)) x / 2) ^ 2 := by
  have hn : 3 ≤ reflectionSites offset N := by
    unfold reflectionSites reflectionCells
    omega
  rw [cycleWeakScaling_affinity _ hn, Real.sq_sqrt (by positivity)]
  ring

private theorem reflectionCellWave_norm (m : ℕ) [NeZero m] (ell : ℤ)
    (v : ℂ × ℂ) (j : ZMod m) : ‖reflectionCellWave m ell v j‖ = ‖v‖ := by
  have hunit : ‖reflectionPhase (reflectionHalfAngle m ell)‖ = 1 := by
    simp [reflectionPhase, Complex.norm_exp, Complex.mul_re]
  simp only [reflectionCellWave, Prod.norm_def, norm_mul, hunit, ZMod.stdAddChar_apply,
    Circle.norm_coe, one_mul, mul_one]

private theorem reflectionCellWave_sub (m : ℕ) [NeZero m] (ell : ℤ)
    (v w : ℂ × ℂ) (j : ZMod m) :
    reflectionCellWave m ell (v - w) j =
      reflectionCellWave m ell v j - reflectionCellWave m ell w j := by
  apply Prod.ext <;> simp only [reflectionCellWave, Prod.fst_sub, Prod.snd_sub] <;> ring

private theorem cycleReflection_sum (m : ℕ) (η : ℝ) (K : Finset ℤ)
    (f : ℤ → CellObservable m) :
    cycleReflection m η (∑ k ∈ K, f k) = ∑ k ∈ K, cycleReflection m η (f k) := by
  funext j
  apply Prod.ext <;>
    simp only [Finset.sum_apply, cycleReflection, Prod.fst_sum, Prod.snd_sum,
      Finset.mul_sum, Finset.sum_add_distrib]

private theorem cellScale_sum (a : ℂ) (K : Finset ℤ) (f : ℤ → ℂ × ℂ) :
    cellScale a (∑ k ∈ K, f k) = ∑ k ∈ K, cellScale a (f k) := by
  change a • (∑ k ∈ K, f k) = ∑ k ∈ K, a • f k
  exact Finset.smul_sum

private def reflectionCellPacket (offset N : ℕ) (K : Finset ℤ)
    (f : ℤ → ℂ × ℂ) : CellObservable (reflectionCells offset N) :=
  letI : NeZero (reflectionCells offset N) := ⟨(reflectionCells_pos offset N).ne'⟩
  ∑ k ∈ K, reflectionCellWave (reflectionCells offset N) (reflectionNearMode N k) (f k)

/-- Embed finitely many physical Fourier amplitudes on the original ring. -/
def reflectionRingPacket (offset N : ℕ) (K : Finset ℤ) (f : ℤ → ℂ × ℂ) :
    ZMod (reflectionSites offset N) → ℂ :=
  reflectionReadCells (reflectionCells offset N) (reflectionCellPacket offset N K f)

private theorem reflectionCellPacket_on_operator (offset N : ℕ) (β : ℝ)
    (K : Finset ℤ) (f : ℤ → ℂ × ℂ) (j : ZMod (reflectionCells offset N)) :
    cellScale (reflectionSites offset N : ℂ)
        (cycleReflection (reflectionCells offset N) (β / (reflectionSites offset N : ℝ))
          (reflectionCellPacket offset N K f) j) =
      reflectionCellPacket offset N K (fun k => reflectionScaledBlock offset β k N (f k)) j := by
  letI : NeZero (reflectionCells offset N) := ⟨(reflectionCells_pos offset N).ne'⟩
  unfold reflectionCellPacket
  rw [cycleReflection_sum]
  simp only [Finset.sum_apply, cellScale_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [cycleReflection_on_wave, ← reflectionCellWave_scale]
  rfl

private theorem reflectionCellPacket_error_le (offset N : ℕ) (β : ℝ)
    (K : Finset ℤ) (f : ℤ → ℂ × ℂ) (j : ZMod (reflectionCells offset N)) :
    ‖reflectionCellPacket offset N K (fun k => reflectionScaledBlock offset β k N (f k)) j -
        reflectionCellPacket offset N K (fun k => diracSymbol β (reflectionMomentum offset k) (f k)) j‖ ≤
      ∑ k ∈ K,
        ‖reflectionScaledBlock offset β k N (f k) - diracSymbol β (reflectionMomentum offset k) (f k)‖ := by
  letI : NeZero (reflectionCells offset N) := ⟨(reflectionCells_pos offset N).ne'⟩
  unfold reflectionCellPacket
  simp only [Finset.sum_apply, ← Finset.sum_sub_distrib, ← reflectionCellWave_sub]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun k _ => reflectionCellWave_norm _ _ _ _))

/-- On every finitely supported Fourier packet the rescaled original ring
operator converges uniformly over all sites to the embedded Dirac action. -/
theorem reflectedRingOperator_packet_limit (offset : ℕ) (β : ℝ) (K : Finset ℤ)
    (f : ℤ → ℂ × ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ZMod (reflectionSites offset N),
      ‖(reflectionSites offset N : ℂ) *
          reflectedRingOperator (reflectionCells offset N) (β / (reflectionSites offset N : ℝ))
            (reflectionRingPacket offset N K f) x -
        reflectionRingPacket offset N K (fun k => diracSymbol β (reflectionMomentum offset k) (f k)) x‖
          < ε := by
  let err (N : ℕ) (k : ℤ) :=
    ‖reflectionScaledBlock offset β k N (f k) - diracSymbol β (reflectionMomentum offset k) (f k)‖
  have hterm (k : ℤ) : Tendsto (fun N => err N k) atTop (𝓝 0) := by
    have h := ((reflectionScaledBlock_tendsto offset β k (f k)).sub
      (tendsto_const_nhds (x := diracSymbol β (reflectionMomentum offset k) (f k)))).norm
    simpa only [sub_self, norm_zero, err] using h
  have hsum : Tendsto (fun N => ∑ k ∈ K, err N k) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (a := fun _ : ℤ => (0 : ℝ)) K (fun k _ => hterm k)
  filter_upwards [hsum.eventually_lt_const hε] with N hN
  intro x
  letI : NeZero (reflectionCells offset N) := ⟨(reflectionCells_pos offset N).ne'⟩
  unfold reflectionRingPacket reflectedRingOperator
  rw [reflectionPullCells_readCells]
  apply lt_of_le_of_lt _ hN
  let j : ZMod (reflectionCells offset N) := ((x.val / 2 : ℕ) : ZMod (reflectionCells offset N))
  have h := reflectionCellPacket_error_le offset N β K f j
  rw [← reflectionCellPacket_on_operator] at h
  unfold reflectionReadCells
  dsimp only
  split
  · exact (norm_fst_le _).trans h
  · exact (norm_snd_le _).trans h

end

end MarkovScattering.Spacetime
