import MarkovScattering.FourPhase
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exchange from independent copies of one measured gate word

The permutation assignment is uniform. Its sign is an optional readout
convention. The two readouts use identical one-particle gates and preparations.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleSpecies.Exchange

variable {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]

abbrev GateWord (X : Type*) := List (X → X → ℂ)

/-- Rows are final-port tests and columns are input site preparations. -/
def transfer (w : GateWord X) (p : J → X) (f : J → X → ℂ) : Matrix J J ℂ :=
  fun a b => FourPhase.applyWord (f a) w (p b)

/-- A single assignment's reward expectation, factored over independent copies. -/
noncomputable def endpointProduct (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    (σ : Equiv.Perm J) : ℂ :=
  ∏ i, FourPhase.observeWord (FourPhase.lift (f (σ i))) w (p i, 0)

/-- Ordinary joint expectation under independent copies of each lifted gate. -/
noncomputable def jointObserveWord (g : (J → X × Fin 4) → ℂ) :
    GateWord X → (J → X × Fin 4) → ℂ
  | [], x => g x
  | A :: tail, x =>
    ∑ y : J → X × Fin 4, (∏ i, (FourPhase.kernel A (x i) (y i) : ℂ)) *
      jointObserveWord g tail y

theorem jointObserveWord_prod (g : J → X × Fin 4 → ℂ) (w : GateWord X)
    (x : J → X × Fin 4) :
    jointObserveWord (fun y => ∏ i, g i (y i)) w x =
      ∏ i, FourPhase.observeWord (g i) w (x i) := by
  classical
  induction w generalizing x with
  | nil => rfl
  | cons A tail ih =>
    simp only [jointObserveWord, FourPhase.observeWord, ih, ← Finset.prod_mul_distrib]
    simpa only [FourPhase.observe, Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset (X × Fin 4)))
        (fun i y => (FourPhase.kernel A (x i) y : ℂ) *
          FourPhase.observeWord (g i) tail y)).symm

theorem endpointProduct_eq_joint (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    (σ : Equiv.Perm J) :
    endpointProduct w p f σ =
      jointObserveWord (fun y => ∏ i, FourPhase.lift (f (σ i)) (y i)) w
        (fun i => (p i, 0)) :=
  (jointObserveWord_prod (fun i => FourPhase.lift (f (σ i))) w (fun i => (p i, 0))).symm

/-- The known positive one-copy scale of the common word, raised to the copy count. -/
noncomputable def wordCalibration (J : Type*) [Fintype J] (w : GateWord X) : ℂ :=
  ((w.map (fun A => (FourPhase.scale A : ℂ))).prod) ^ Fintype.card J

noncomputable def assignmentWeight (J : Type*) [Fintype J] [DecidableEq J] : ℝ :=
  (Fintype.card (Equiv.Perm J) : ℝ)⁻¹

theorem assignmentWeight_nonneg : 0 ≤ assignmentWeight J := by
  unfold assignmentWeight
  positivity

theorem assignmentWeight_sum : ∑ _ : Equiv.Perm J, assignmentWeight J = 1 := by
  classical
  have h : (Fintype.card (Equiv.Perm J) : ℝ) ≠ 0 := by positivity
  simp [assignmentWeight, nsmul_eq_mul, h]

noncomputable def signedMean (w : GateWord X) (p : J → X) (f : J → X → ℂ) : ℂ :=
  (∑ σ : Equiv.Perm J, Equiv.Perm.sign σ • endpointProduct w p f σ) /
    (Fintype.card (Equiv.Perm J) : ℂ)

noncomputable def unsignedMean (w : GateWord X) (p : J → X) (f : J → X → ℂ) : ℂ :=
  (∑ σ : Equiv.Perm J, endpointProduct w p f σ) / (Fintype.card (Equiv.Perm J) : ℂ)

omit [DecidableEq J] in
private theorem endpointProduct_eq (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    (σ : Equiv.Perm J) :
    endpointProduct w p f σ = (∏ i, transfer w p f (σ i) i) / wordCalibration J w := by
  simp only [endpointProduct, FourPhase.observe_word]
  change (∏ i, (1 * transfer w p f (σ i) i) /
    ((w.map (fun A => (FourPhase.scale A : ℂ))).prod)) = _
  simp [wordCalibration, Finset.prod_div_distrib]

/-- The signed mean is the Slater determinant divided by the known calibration. -/
theorem signedMean_eq_det (w : GateWord X) (p : J → X) (f : J → X → ℂ) :
    signedMean w p f =
      (transfer w p f).det / (wordCalibration J w * (Fintype.card (Equiv.Perm J) : ℂ)) := by
  simp only [signedMean, Matrix.det_apply, ← div_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [endpointProduct_eq, smul_div_assoc]

omit [DecidableEq X] in
private theorem wordScale_ne_zero (w : GateWord X) :
    ((w.map (fun A => (FourPhase.scale A : ℂ))).prod) ≠ 0 := by
  induction w with
  | nil => simp
  | cons A tail ih =>
    simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr (FourPhase.scale_pos A).ne') ih

/-- Applying the two experimentally known normalizations recovers the determinant. -/
theorem calibrate_signedMean (w : GateWord X) (p : J → X) (f : J → X → ℂ) :
    signedMean w p f * (wordCalibration J w * (Fintype.card (Equiv.Perm J) : ℂ)) =
      (transfer w p f).det := by
  have h : (Fintype.card (Equiv.Perm J) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm J)
  rw [signedMean_eq_det]
  exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (wordScale_ne_zero w)) h)

/-- Dropping the assignment signs gives the permanent with the same calibration. -/
theorem unsignedMean_eq_permanent (w : GateWord X) (p : J → X) (f : J → X → ℂ) :
    unsignedMean w p f =
      (∑ σ : Equiv.Perm J, ∏ i, transfer w p f (σ i) i) /
        (wordCalibration J w * (Fintype.card (Equiv.Perm J) : ℂ)) := by
  simp only [unsignedMean, endpointProduct_eq, ← div_div, Finset.sum_div]

theorem signedMean_zero_of_repeated_test (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    {a b : J} (hab : a ≠ b) (h : f a = f b) : signedMean w p f = 0 := by
  have hrows : transfer w p f a = transfer w p f b := by funext i; simp [transfer, h]
  simp [signedMean_eq_det, Matrix.det_zero_of_row_eq hab hrows]

theorem signedMean_zero_of_repeated_prep (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    {a b : J} (hab : a ≠ b) (h : p a = p b) : signedMean w p f = 0 := by
  have hcols : ∀ i, transfer w p f i a = transfer w p f i b := by simp [transfer, h]
  simp [signedMean_eq_det, Matrix.det_zero_of_column_eq hab hcols]

theorem signedMean_swap_tests (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    {a b : J} (hab : a ≠ b) :
    signedMean w p (f ∘ Equiv.swap a b) = - signedMean w p f := by
  rw [signedMean_eq_det, signedMean_eq_det]
  change ((transfer w p f).submatrix (Equiv.swap a b) id).det / _ = _
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hab]
  simp [neg_div]

theorem signedMean_swap_preps (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    {a b : J} (hab : a ≠ b) :
    signedMean w (p ∘ Equiv.swap a b) f = - signedMean w p f := by
  rw [signedMean_eq_det, signedMean_eq_det]
  change ((transfer w p f).submatrix id (Equiv.swap a b)).det / _ = _
  rw [Matrix.det_permute', Equiv.Perm.sign_swap hab]
  simp [neg_div]

theorem unsignedMean_relabel_tests (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    (τ : Equiv.Perm J) : unsignedMean w p (f ∘ τ) = unsignedMean w p f := by
  rw [unsignedMean_eq_permanent, unsignedMean_eq_permanent]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => ∏ i, transfer w p f (σ i) i)

theorem unsignedMean_relabel_preps (w : GateWord X) (p : J → X) (f : J → X → ℂ)
    (τ : Equiv.Perm J) : unsignedMean w (p ∘ τ) f = unsignedMean w p f := by
  rw [unsignedMean_eq_permanent, unsignedMean_eq_permanent]
  congr 1
  calc
    _ = ∑ σ : Equiv.Perm J, ∏ i, transfer w p f ((σ * τ.symm) i) i := by
      apply Finset.sum_congr rfl
      intro σ _
      exact Fintype.prod_equiv τ _ _ (by simp [transfer])
    _ = _ := Equiv.sum_comp (Equiv.mulRight τ.symm) (fun σ => ∏ i, transfer w p f (σ i) i)

/-- A common one-site supplied gate gives distinct signed and unsigned observations. -/
theorem repeatedPort_competing_readouts :
    signedMean [fun _ _ : Unit => 1] (fun _ : Fin 2 => ()) (fun _ _ => 1) = 0 ∧
    unsignedMean [fun _ _ : Unit => 1] (fun _ : Fin 2 => ()) (fun _ _ => 1) ≠ 0 := by
  refine ⟨signedMean_zero_of_repeated_prep _ _ _ (by decide : (0 : Fin 2) ≠ 1) rfl, ?_⟩
  rw [unsignedMean_eq_permanent]
  have h : (Fintype.card (Equiv.Perm (Fin 2)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm (Fin 2))
  have htransfer (i j : Fin 2) :
      transfer [fun _ _ : Unit => 1] (fun _ : Fin 2 => ()) (fun _ _ => 1) i j = 1 := by
    simp [transfer, FourPhase.applyWord, FourPhase.act]
  simp only [htransfer, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_ne_zero h (mul_ne_zero (pow_ne_zero _ (wordScale_ne_zero _)) h)

end MarkovScattering.ParticleSpecies.Exchange
