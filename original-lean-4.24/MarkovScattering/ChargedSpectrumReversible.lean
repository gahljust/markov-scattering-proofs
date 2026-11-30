import MarkovScattering.ChargedSpectrumSites
import MarkovScattering.InteractionSymmetryTrace
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! A reversible finite walk has a real spectral frame with the analysis
matrix determined by its positive stationary weights. -/

namespace MarkovScattering.ChargedSpectrum.Sites
open Matrix
noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Regard the real transition matrix as an operator on complex functions. -/
def complexKernel (P : Matrix A A ℝ) : Matrix A A ℂ := fun x y => P x y

def DetailedBalance (P : Matrix A A ℝ) (π : A → ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

private def sqrtWeight (π : A → ℝ) (x : A) : ℂ := (Real.sqrt (π x) : ℂ)
private def diagonalWeight (π : A → ℝ) : Matrix A A ℂ := Matrix.diagonal (sqrtWeight π)
private def inverseDiagonalWeight (π : A → ℝ) : Matrix A A ℂ :=
  Matrix.diagonal (fun x => (sqrtWeight π x)⁻¹)

omit [Fintype A] [DecidableEq A] in
private theorem sqrtWeight_ne (π : A → ℝ) (hπ : ∀ x, 0 < π x) (x : A) :
    sqrtWeight π x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hπ x)).ne'

private theorem diagonal_inverse (π : A → ℝ) (hπ : ∀ x, 0 < π x) :
    diagonalWeight π * inverseDiagonalWeight π = 1 ∧
      inverseDiagonalWeight π * diagonalWeight π = 1 := by
  constructor
  · unfold diagonalWeight inverseDiagonalWeight
    rw [diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (sqrtWeight_ne π hπ _), diagonal_one]
  · unfold diagonalWeight inverseDiagonalWeight
    rw [diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (sqrtWeight_ne π hπ _), diagonal_one]

private def hermitianKernel (P : Matrix A A ℝ) (π : A → ℝ) : Matrix A A ℂ :=
  diagonalWeight π * complexKernel P * inverseDiagonalWeight π

private theorem symmetrized_hermitian (P : Matrix A A ℝ) (π : A → ℝ)
    (hπ : ∀ x, 0 < π x) (hP : DetailedBalance P π) :
    (hermitianKernel P π).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
  simp only [Matrix.conjTranspose_apply, hermitianKernel, diagonalWeight, inverseDiagonalWeight,
    Matrix.mul_diagonal, Matrix.diagonal_mul, sqrtWeight, complexKernel]
  have hx := (Real.sqrt_pos.mpr (hπ x)).ne'
  have hy := (Real.sqrt_pos.mpr (hπ y)).ne'
  have h : Real.sqrt (π y) * P y x * (Real.sqrt (π x))⁻¹ =
      Real.sqrt (π x) * P x y * (Real.sqrt (π y))⁻¹ := by
    field_simp [hx,hy]
    calc
      _ = Real.sqrt (π y)^2 * P y x := by ring
      _ = π y * P y x := by rw [Real.sq_sqrt (hπ y).le]
      _ = π x * P x y := (hP x y).symm
      _ = Real.sqrt (π x)^2 * P x y := by rw [Real.sq_sqrt (hπ x).le]
      _ = _ := by ring
  have hc := congrArg (fun t : ℝ => (t : ℂ)) h
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal] using hc

/-- Detailed balance and positive weights produce a Hermitian spectral frame.
The coefficient in the analysis matrix is exactly the weighted conjugate of
the corresponding synthesis vector. -/
theorem reversible_frame (P : Matrix A A ℝ) (π : A → ℝ)
    (hπ : ∀ x, 0 < π x) (hP : DetailedBalance P π) :
    ∃ F : Frame (complexKernel P), ∀ a x, F.analyze a x = star (F.synth x a) * (π x : ℂ) := by
  let D := diagonalWeight π
  let Di := inverseDiagonalWeight π
  let H := hermitianKernel P π
  have hH : H.IsHermitian := symmetrized_hermitian P π hπ hP
  let U : Matrix A A ℂ := hH.eigenvectorUnitary
  let L : Matrix A A ℂ := Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ))
  have hD : D * Di = 1 := (diagonal_inverse π hπ).1
  have hDi : Di * D = 1 := (diagonal_inverse π hπ).2
  have hu : U * star U = 1 := unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hus : star U * U = 1 := unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * L * star U := hH.spectral_theorem
  have hF : (Di * U) * (star U * D) = 1 := by
    calc
      _ = Di * (U * star U) * D := by simp only [mul_assoc]
      _ = 1 := by rw [hu, mul_one, hDi]
  have hG : (star U * D) * (Di * U) = 1 := by
    calc
      _ = star U * (D * Di) * U := by simp only [mul_assoc]
      _ = 1 := by rw [hD, mul_one, hus]
  have hK : complexKernel P = (Di * U) * L * (star U * D) := by
    calc
      _ = Di * H * D := by
        change _ = Di * (D * complexKernel P * Di) * D
        have hh : Di * (D * complexKernel P * Di) * D =
            (Di * D) * complexKernel P * (Di * D) := by simp only [mul_assoc]
        rw [hh, hDi, one_mul, mul_one]
      _ = _ := by rw [hspec]; simp only [mul_assoc]
  refine ⟨⟨Di * U,star U * D,hH.eigenvalues,hF,hG,hK⟩,?_⟩
  intro a x
  change (star U * D) a x = star ((Di * U) x a) * (π x : ℂ)
  simp only [D, Di, diagonalWeight, inverseDiagonalWeight, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.star_apply, sqrtWeight,
    Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
  have hx : (Real.sqrt (π x) : ℂ) ≠ 0 := sqrtWeight_ne π hπ x
  have hs : (Real.sqrt (π x) : ℂ)^2 = (π x : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (hπ x).le)
  rw [← hs]
  field_simp [hx]

/-- The synthesis columns are eigenvectors of the original walk, in site
coordinates, with the gains specified by the frame. -/
theorem Frame.synthesis_eigenvector {P : Matrix A A ℂ} (F : Frame P) (x a : A) :
    (∑ y, P x y * F.synth y a) = (F.gain a : ℂ) * F.synth x a := by
  let L := Matrix.diagonal (fun a => (F.gain a : ℂ))
  have h : P * F.synth = F.synth * L := by
    calc
      _ = (F.synth * L * F.analyze) * F.synth :=
        congrArg (fun Q : Matrix A A ℂ => Q * F.synth) F.kernel_eq
      _ = F.synth * L * (F.analyze * F.synth) := by simp only [mul_assoc]
      _ = _ := by rw [F.analyze_synth, mul_one]
  have he := congrFun (congrFun h x) a
  rw [Matrix.mul_apply, Matrix.mul_diagonal, mul_comm] at he
  exact he

/-- Every spectral gain of a real stochastic kernel is in the closed unit range.
This also bounds the nonnegative Laplacian shifts `1-gain` by two. -/
theorem Frame.stochastic_gain_abs_le_one (P : Matrix A A ℝ) (F : Frame (complexKernel P))
    (hP : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y = 1) (a : A) :
    |F.gain a| ≤ 1 := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun y => ‖F.synth y a‖)
    ⟨a,Finset.mem_univ a⟩
  have hxpos : 0 < ‖F.synth x a‖ := by
    by_contra! h
    have hz (y : A) : F.synth y a = 0 :=
      norm_eq_zero.mp (le_antisymm ((hx y (Finset.mem_univ y)).trans h) (norm_nonneg _))
    have he := congrFun (congrFun F.analyze_synth a) a
    rw [Matrix.mul_apply, Matrix.one_apply, if_pos rfl] at he
    simp [hz] at he
  have hle : |F.gain a| * ‖F.synth x a‖ ≤ ‖F.synth x a‖ := by
    calc
      _ = ‖(F.gain a : ℂ) * F.synth x a‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ y, (complexKernel P x y) * F.synth y a‖ := by rw [F.synthesis_eigenvector]
      _ ≤ ∑ y, ‖(complexKernel P x y) * F.synth y a‖ := norm_sum_le _ _
      _ ≤ ∑ y, P x y * ‖F.synth x a‖ := by
        apply Finset.sum_le_sum
        intro y hy
        rw [norm_mul]
        change ‖(P x y : ℂ)‖ * ‖F.synth y a‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP x y)]
        exact mul_le_mul_of_nonneg_left (hx y hy) (hP x y)
      _ = _ := by rw [← Finset.sum_mul, hs x, one_mul]
  by_contra! hah
  have hk := mul_lt_mul_of_pos_right hah hxpos
  rw [one_mul] at hk
  exact (not_lt_of_ge hle) hk

/-- A nonempty stochastic state space has a gain-one mode in any frame:
the constant site function is fixed by the transition matrix. -/
theorem Frame.exists_gain_one [Nonempty A] (P : Matrix A A ℝ) (F : Frame (complexKernel P))
    (hs : ∀ x, ∑ y, P x y = 1) : ∃ a, F.gain a = 1 := by
  classical
  let u : A → ℂ := fun _ => 1
  let L := Matrix.diagonal (fun a => (F.gain a : ℂ))
  have hu : complexKernel P *ᵥ u = u := by
    funext x
    simp only [Matrix.mulVec, dotProduct, u, mul_one, complexKernel, ← Complex.ofReal_sum,
      hs, Complex.ofReal_one]
  let v := F.analyze *ᵥ u
  have ha : F.analyze * complexKernel P = L * F.analyze := by
    calc
      _ = F.analyze * (F.synth * L * F.analyze) :=
        congrArg (fun Q : Matrix A A ℂ => F.analyze * Q) F.kernel_eq
      _ = (F.analyze * F.synth) * (L * F.analyze) := by simp only [mul_assoc]
      _ = _ := by rw [F.analyze_synth, one_mul]
  have hLv : L *ᵥ v = v := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, ← ha, ← Matrix.mulVec_mulVec, hu]
  have hBack : F.synth *ᵥ v = u := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, F.synth_analyze, Matrix.one_mulVec]
  have hNonzero : ∃ a, v a ≠ 0 := by
    by_contra! h
    have hz : v = 0 := funext h
    rw [hz, Matrix.mulVec_zero] at hBack
    obtain ⟨x⟩ := ‹Nonempty A›
    have he := congrFun hBack x
    exact zero_ne_one he
  obtain ⟨a, hna⟩ := hNonzero
  have he := congrFun hLv a
  change (Matrix.diagonal (fun a => (F.gain a : ℂ)) *ᵥ v) a = v a at he
  rw [Matrix.mulVec_diagonal] at he
  have hgain : (F.gain a : ℂ) = 1 := by
    apply mul_right_cancel₀ hna
    simpa only [one_mul] using he
  exact ⟨a, by exact_mod_cast hgain⟩

open InteractionSymmetry

def siteWeightTotal (π : A → ℝ) : ℝ := ∑ x, π x

omit [DecidableEq A] in
private theorem siteWeightTotal_pos (π : A → ℝ) (hπ : ∀ x, 0 < π x) (x₀ : A) :
    0 < siteWeightTotal π :=
  Finset.sum_pos (fun x _ => hπ x) ⟨x₀,Finset.mem_univ x₀⟩

private def siteProbability (π : A → ℝ) (x : A) : ℝ := π x / siteWeightTotal π

omit [DecidableEq A] in
private theorem siteProbability_pos (π : A → ℝ) (hπ : ∀ x, 0 < π x) (x₀ x : A) :
    0 < siteProbability π x := div_pos (hπ x) (siteWeightTotal_pos π hπ x₀)

omit [DecidableEq A] in
private theorem siteProbability_sum (π : A → ℝ) (hπ : ∀ x, 0 < π x) (x₀ : A) :
    ∑ x, siteProbability π x = 1 := by
  simp only [siteProbability, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (siteWeightTotal_pos π hπ x₀).ne'

/-- Positive normalized stationary weights are sampled by a proper
two-copy first-positive-time window. -/
def stationarySiteProbe (π : A → ℝ) (hπ : ∀ x, 0 < π x) (x₀ : A) :=
  refreshChain (siteProbability π) (siteProbability_pos π hπ x₀) (siteProbability_sum π hπ x₀) x₀

theorem stationarySiteProbe_trace (π : A → ℝ) (hπ : ∀ x, 0 < π x) (x₀ x y : A) :
    (stationarySiteProbe π hπ x₀).traceKernel (visible A) (observed x) (observed y) =
      π y / siteWeightTotal π :=
  trace_refresh (siteProbability π) (siteProbability_pos π hπ x₀) (siteProbability_sum π hπ x₀) x₀ x y

/-- An actual shared-site measurement of the two incoming synthesis vectors
and the conjugated outgoing one. -/
def measuredSharedFusion {P : Matrix A A ℂ} (F : Frame P) (π : A → ℝ)
    (hπ : ∀ x, 0 < π x) (x₀ a b c : A) : ℂ :=
  ∑ x, ((stationarySiteProbe π hπ x₀).traceKernel (visible A) (observed x₀) (observed x) : ℂ) *
    (star (F.synth x a) * (F.synth x b * F.synth x c))

/-- The actual relative-frequency trace measures the frame's shared-site
vertex, with the total weight restoring the measure normalization. -/
theorem weighted_fusion_eq_site_readout {P : Matrix A A ℂ} (F : Frame P) (π : A → ℝ)
    (hπ : ∀ x, 0 < π x)
    (hF : ∀ a x, F.analyze a x = star (F.synth x a) * (π x : ℂ))
    (x₀ a b c : A) :
    F.fusion a b c = (siteWeightTotal π : ℂ) * measuredSharedFusion F π hπ x₀ a b c := by
  unfold Frame.fusion measuredSharedFusion
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hF, stationarySiteProbe_trace, Complex.ofReal_div]
  have hz : (siteWeightTotal π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (siteWeightTotal_pos π hπ x₀).ne'
  field_simp [hz]

/-- Every positive reversible site kernel has a frame whose complete
interaction tensor is measured by the same shared-site probe. -/
theorem reversible_frame_with_measured_fusion (P : Matrix A A ℝ) (π : A → ℝ)
    (hπ : ∀ x, 0 < π x) (hP : DetailedBalance P π) :
    ∃ F : Frame (complexKernel P),
      (∀ a x, F.analyze a x = star (F.synth x a) * (π x : ℂ)) ∧
      ∀ x₀ a b c, F.fusion a b c = (siteWeightTotal π : ℂ) * measuredSharedFusion F π hπ x₀ a b c := by
  obtain ⟨F,hF⟩ := reversible_frame P π hπ hP
  exact ⟨F,hF, weighted_fusion_eq_site_readout F π hπ hF⟩

/-- The full conclusion for an actual finite rooted stochastic chain with
detailed balance: real bounded gains, a constant gain-one mode, and
an exactly measured interaction tensor. -/
theorem rooted_reversible_frame (M : FiniteReturn.RootedChain A)
    (hM : DetailedBalance (Matrix.of M.P) M.mass) :
    ∃ F : Frame (complexKernel (Matrix.of M.P)),
      (∀ a, |F.gain a| ≤ 1) ∧ (∃ a, F.gain a = 1) ∧
      (∀ a x, F.analyze a x = star (F.synth x a) * (M.mass x : ℂ)) ∧
      (∀ x₀ a b c, F.fusion a b c =
        (siteWeightTotal M.mass : ℂ) * measuredSharedFusion F M.mass M.positive x₀ a b c) := by
  letI : Nonempty A := ⟨M.root⟩
  obtain ⟨F,hF,hfusion⟩ := reversible_frame_with_measured_fusion (Matrix.of M.P) M.mass M.positive hM
  exact ⟨F, F.stochastic_gain_abs_le_one (Matrix.of M.P) M.nonneg M.rowSum,
    F.exists_gain_one (Matrix.of M.P) M.rowSum, hF, hfusion⟩

/-- Nonnegative spectral scaling confines all masses of a stochastic frame
to the certified band of width twice the scale. -/
theorem Frame.mass_mem_band {P : Matrix A A ℂ} (F : Frame P)
    (hF : ∀ a, |F.gain a| ≤ 1) (offset scale : ℝ) (hs : 0 ≤ scale) (a : A) :
    offset ≤ F.mass offset scale a ∧ F.mass offset scale a ≤ offset+2*scale := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hF a)
  have hp : 0 ≤ scale * (1-F.gain a) := mul_nonneg hs (sub_nonneg.mpr hu)
  have hq : scale * (1-F.gain a) ≤ scale * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  unfold Frame.mass
  constructor <;> linarith

/-- A virtuality strictly outside the band cannot hit any propagator pole. -/
theorem Frame.denominator_ne_outside_band {P : Matrix A A ℂ} (F : Frame P)
    (hF : ∀ a, |F.gain a| ≤ 1) (offset scale s : ℝ) (hs : 0 ≤ scale)
    (hout : s < offset ∨ offset+2*scale < s) (a : A) :
    F.denominator offset scale s a ≠ 0 := by
  obtain ⟨hmin,hmax⟩ := F.mass_mem_band hF offset scale hs a
  unfold Frame.denominator
  apply Complex.ofReal_ne_zero.mpr
  rcases hout with h | h
  · exact (sub_neg.mpr (h.trans_le hmin)).ne
  · exact (sub_pos.mpr (hmax.trans_lt h)).ne'

/-- For a genuine reversible stochastic chain the all-multiplicity tree
prediction has an explicitly certified off-pole domain. Its full set of
vertices is measured by one stationary shared-site first-hit readout. -/
theorem rooted_reversible_planar_prediction_off_band (M : FiniteReturn.RootedChain A)
    (hM : DetailedBalance (Matrix.of M.P) M.mass) {m : ℕ} (offset scale : ℝ) (hs : 0 ≤ scale)
    (X : Finset (Fin m) → ℝ) (ext : ℕ → A → ℂ)
    (hout : ∀ S, S.Nonempty → S ≠ Finset.univ → WordGeometry.Interval S →
      X S < offset ∨ offset+2*scale < X S) :
    ∃ F : Frame (complexKernel (Matrix.of M.P)),
      (∀ x₀ a b c, F.fusion a b c =
        (siteWeightTotal M.mass : ℂ) * measuredSharedFusion F M.mass M.positive x₀ a b c) ∧
      (∀ a, SpeciesTree.observe (F.speciesData offset scale X ext) Finset.univ 0 a =
        ∑ T ∈ WordPlanarTrees.trees Finset.univ,
          (F.analyze *ᵥ siteDiagram
            (fun S => (kinetic (complexKernel (Matrix.of M.P)) offset scale (X S))⁻¹)
            ext T 0) a) := by
  obtain ⟨F,hF,_,_,hm⟩ := rooted_reversible_frame M hM
  refine ⟨F,hm,fun a => observe_eq_site_resolvent F offset scale X ext ?_ a⟩
  intro S hN hP hI j
  exact F.denominator_ne_outside_band hF offset scale (X S) hs (hout S hN hP hI) j

end
end MarkovScattering.ChargedSpectrum.Sites
