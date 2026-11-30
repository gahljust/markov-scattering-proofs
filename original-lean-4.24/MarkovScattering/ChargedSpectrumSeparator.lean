import MarkovScattering.ChargedSpectrumSites
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Search for a separating field in finitely many measured coefficient
vectors. The bound depends only on the number of sites. -/

namespace MarkovScattering.ChargedSpectrum.Sites

open Matrix Polynomial
open scoped Polynomial

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] {P : Matrix A A ℂ}

def separatorWeights (t : ℂ) : A → ℂ :=
  fun j => t ^ (Fintype.equivFin A j).val

def separatorBound (n : ℕ) : ℕ := (n+n*n)*(n-1)

/-- Row polynomials encode the values of the measured trial field at each
hidden site. The distinct coefficient positions follow the measured basis. -/
def Frame.rowPolynomial (F : Frame P) (x : A) : ℂ[X] :=
  ∑ j, Polynomial.monomial (Fintype.equivFin A j).val (F.synth x j)

theorem Frame.rowPolynomial_eval (F : Frame P) (x : A) (t : ℂ) :
    (F.rowPolynomial x).eval t = (F.synth *ᵥ separatorWeights t) x := by
  simp [rowPolynomial,separatorWeights,Matrix.mulVec,dotProduct,Polynomial.eval_finset_sum]

private theorem rowPolynomial_coeff (F : Frame P) (x j : A) :
    (F.rowPolynomial x).coeff (Fintype.equivFin A j).val = F.synth x j := by
  unfold Frame.rowPolynomial
  rw [Polynomial.finset_sum_coeff]
  have h (j' : A) :
      (Fintype.equivFin A j').val = (Fintype.equivFin A j).val ↔ j' = j :=
    ⟨fun e => (Fintype.equivFin A).injective (Fin.ext e),fun e => congrArg (fun i : A => (Fintype.equivFin A i).val) e⟩
  simp [Polynomial.coeff_monomial,h,eq_comm]

private theorem rowPolynomial_ne_zero (F : Frame P) (x : A) : F.rowPolynomial x ≠ 0 := by
  intro h
  have hz (j : A) : F.synth x j = 0 := by rw [← rowPolynomial_coeff F x j,h,coeff_zero]
  have he := congrArg (fun M : Matrix A A ℂ => M x x) F.synth_analyze
  simp [Matrix.mul_apply,hz] at he

private theorem rowPolynomial_injective (F : Frame P) : Function.Injective F.rowPolynomial := by
  intro x y he
  by_contra hxy
  have h (j : A) : F.synth x j = F.synth y j := by
    rw [← rowPolynomial_coeff F x j,← rowPolynomial_coeff F y j,he]
  have hx := congrArg (fun M : Matrix A A ℂ => M x x) F.synth_analyze
  have hy := congrArg (fun M : Matrix A A ℂ => M y x) F.synth_analyze
  have heq : ∑ j, F.synth x j * F.analyze j x = ∑ j, F.synth y j * F.analyze j x :=
    Finset.sum_congr rfl (fun j _ => by rw [h j])
  simp only [Matrix.mul_apply,Matrix.one_apply_eq] at hx
  simp only [Matrix.mul_apply,Matrix.one_apply_ne (Ne.symm hxy)] at hy
  exact one_ne_zero (hx.symm.trans (heq.trans hy))

private theorem rowPolynomial_degree (F : Frame P) (x : A) :
    (F.rowPolynomial x).natDegree ≤ Fintype.card A - 1 := by
  unfold Frame.rowPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Fintype.equivFin A j).isLt)

private def sitePairs (A : Type*) [Fintype A] [DecidableEq A] : Finset (A × A) :=
  Finset.univ.filter (fun xy => xy.1 ≠ xy.2)

private def separatorPolynomial (F : Frame P) : ℂ[X] :=
  (∏ x, F.rowPolynomial x) *
    ∏ xy ∈ sitePairs A, (F.rowPolynomial xy.1 - F.rowPolynomial xy.2)

private theorem separatorPolynomial_ne_zero (F : Frame P) : separatorPolynomial F ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun x _ => rowPolynomial_ne_zero F x)) ?_
  refine Finset.prod_ne_zero_iff.mpr (fun xy hxy => sub_ne_zero.mpr ?_)
  exact fun he => ((Finset.mem_filter.mp hxy).2) (rowPolynomial_injective F he)

private theorem separatorPolynomial_degree (F : Frame P) :
    (separatorPolynomial F).natDegree ≤ separatorBound (Fintype.card A) := by
  let n := Fintype.card A
  have hc : (sitePairs A).card ≤ n*n := by
    unfold sitePairs
    simpa [n,Fintype.card_prod] using Finset.card_filter_le Finset.univ (fun xy : A × A => xy.1 ≠ xy.2)
  have hrow : (∏ x, F.rowPolynomial x).natDegree ≤ n*(n-1) := by
    calc
      _ ≤ ∑ x, (F.rowPolynomial x).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _ : A, (n-1) := Finset.sum_le_sum (fun x _ => rowPolynomial_degree F x)
      _ = _ := by simp [n]
  have hdiff : (∏ xy ∈ sitePairs A, (F.rowPolynomial xy.1 - F.rowPolynomial xy.2)).natDegree ≤
      (sitePairs A).card*(n-1) := by
    calc
      _ ≤ ∑ xy ∈ sitePairs A, (F.rowPolynomial xy.1 - F.rowPolynomial xy.2).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ xy ∈ sitePairs A, (n-1) := Finset.sum_le_sum (fun xy _ =>
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (rowPolynomial_degree F xy.1) (rowPolynomial_degree F xy.2)))
      _ = _ := by simp
  unfold separatorPolynomial separatorBound
  exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hrow
    (hdiff.trans (Nat.mul_le_mul_right _ hc)))).trans_eq (Nat.add_mul _ _ _).symm

private theorem exists_eval_ne_zero (p : ℂ[X]) (hp : p ≠ 0) (n : ℕ)
    (hn : p.natDegree ≤ n) : ∃ t : ℕ, t ≤ n ∧ p.eval (t : ℂ) ≠ 0 := by
  classical
  by_contra! h
  let castNat : ℕ ↪ ℂ := ⟨fun n => n, Nat.cast_injective⟩
  let samples := (Finset.range (n+1)).map castNat
  have hr : samples.val ⊆ p.roots := by
    intro t ht
    have ht' : t ∈ samples := ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht'
    exact (Polynomial.mem_roots hp).2 (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hc : samples.card ≤ p.natDegree := Polynomial.card_le_degree_of_subset_roots hr
  have hs : samples.card = n+1 := by simp [samples]
  omega

/-- Every finite frame admits a trial field with nonzero, mutually distinct
site values. Testing the integer powers from zero up to the displayed
bound is enough, independently of the unknown site basis. -/
theorem Frame.exists_finite_separator (F : Frame P) :
    ∃ t : ℕ, t ≤ separatorBound (Fintype.card A) ∧
      (∀ x, (F.synth *ᵥ separatorWeights (t : ℂ)) x ≠ 0) ∧
      Function.Injective (F.synth *ᵥ separatorWeights (t : ℂ)) := by
  obtain ⟨t,ht,he⟩ := exists_eval_ne_zero _ (separatorPolynomial_ne_zero F) _
    (separatorPolynomial_degree F)
  simp only [separatorPolynomial,Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_sub,
    F.rowPolynomial_eval] at he
  refine ⟨t,ht,?_,?_⟩
  · intro x hx
    apply he
    rw [Finset.prod_eq_zero (Finset.mem_univ x) hx,zero_mul]
  · intro x y h
    by_contra hn
    apply he
    have hm : (x,y) ∈ sitePairs A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    rw [Finset.prod_eq_zero hm (sub_eq_zero.mpr h),mul_zero]

/-- Multiplication by a measured coefficient field. Its entries require
only the measured structure constants and the trial coefficients. -/
def Frame.measuredMultiplication (F : Frame P) (v : A → ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, F.fusion a b c * v b

def Frame.diagonalSites (F : Frame P) : (A → ℂ) →ₐ[ℂ] Matrix A A ℂ where
  toFun x := F.analyze * diagonal x * F.synth
  map_zero' := by
    change F.analyze * diagonal (fun _ : A => (0 : ℂ)) * F.synth = 0
    simp
  map_one' := by simp [F.analyze_synth]
  map_add' x y := by
    change F.analyze * diagonal (fun i => x i + y i) * F.synth = _
    rw [← diagonal_add]
    simp only [Matrix.add_mul,Matrix.mul_add]
  map_mul' x y := by
    change F.analyze * diagonal (fun i => x i * y i) * F.synth = _
    rw [← diagonal_mul_diagonal']
    calc
      F.analyze * (diagonal x * diagonal y) * F.synth =
          F.analyze * (diagonal x * (F.synth * F.analyze) * diagonal y) * F.synth := by
        rw [F.synth_analyze,mul_one]
      _ = _ := by simp only [mul_assoc]
  commutes' r := by
    change F.analyze * diagonal (fun _ => r) * F.synth = _
    have hr : diagonal (fun _ : A => r) = r • (1 : Matrix A A ℂ) := by
      ext x y
      by_cases h : x=y <;> simp [h]
    rw [hr,Matrix.mul_smul,Matrix.smul_mul,mul_one,F.analyze_synth,
      Algebra.algebraMap_eq_smul_one]

theorem Frame.measuredMultiplication_eq (F : Frame P) (v : A → ℂ) :
    F.measuredMultiplication v = F.diagonalSites (F.synth *ᵥ v) := by
  ext a c
  change (∑ b, F.fusion a b c * v b) =
    (F.analyze * diagonal (F.synth *ᵥ v) * F.synth) a c
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.mulVec,dotProduct,Frame.fusion,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem Frame.measuredMultiplication_charpoly (F : Frame P) (v : A → ℂ) :
    (F.measuredMultiplication v).charpoly = ∏ x, (X - C ((F.synth *ᵥ v) x)) := by
  rw [F.measuredMultiplication_eq]
  change (F.analyze * diagonal (F.synth *ᵥ v) * F.synth).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← mul_assoc,F.synth_analyze,one_mul,Matrix.charpoly_diagonal]

/-- The site values are identifiable as the roots of the measured
multiplication matrix's characteristic polynomial. -/
theorem Frame.mem_measuredMultiplication_roots (F : Frame P) (v : A → ℂ) (z : ℂ) :
    z ∈ (F.measuredMultiplication v).charpoly.roots ↔ ∃ x, (F.synth *ᵥ v) x = z := by
  rw [F.measuredMultiplication_charpoly]
  have hp : (∏ x, (X - C ((F.synth *ᵥ v) x))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x _ => Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.mem_roots hp,Polynomial.IsRoot,Polynomial.eval_prod,Finset.prod_eq_zero_iff]
  simp [sub_eq_zero,eq_comm]

/-- A scalar interpolation polynomial indexed by a distinct site value.
Its factors use only those values, obtained as measured matrix roots. -/
def siteIndicatorPolynomial (values : A → ℂ) (x : A) : ℂ[X] :=
  ∏ y ∈ Finset.univ.erase x, C ((values x-values y)⁻¹) * (X-C (values y))

theorem siteIndicatorPolynomial_eval (values : A → ℂ) (h : Function.Injective values) (x y : A) :
    (siteIndicatorPolynomial values x).eval (values y) = if y = x then 1 else 0 := by
  simp only [siteIndicatorPolynomial,Polynomial.eval_prod,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_sub,Polynomial.eval_X]
  by_cases he : y = x
  · subst y
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro a ha
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun hh => (Finset.mem_erase.mp ha).1 (h hh).symm))
  · rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩) (by simp)

/-- Evaluating the interpolation polynomial at the measured multiplication
matrix recovers the rank-one site projector in measured coordinates. -/
theorem Frame.measured_site_projector (F : Frame P) (v : A → ℂ)
    (h : Function.Injective (F.synth *ᵥ v)) (x : A) :
    Polynomial.aeval (F.measuredMultiplication v) (siteIndicatorPolynomial (F.synth *ᵥ v) x) =
      F.diagonalSites (fun y => if y = x then 1 else 0) := by
  rw [F.measuredMultiplication_eq,Polynomial.aeval_algHom_apply (F.diagonalSites)]
  congr 1
  funext y
  rw [show (Polynomial.aeval (F.synth *ᵥ v) (siteIndicatorPolynomial (F.synth *ᵥ v) x)) y =
      (siteIndicatorPolynomial (F.synth *ᵥ v) x).eval ((F.synth *ᵥ v) y) by
    rw [Polynomial.aeval_pi_apply₂]
    simp [Polynomial.aeval_def]]
  exact siteIndicatorPolynomial_eval _ h _ _

/-- The complete observed spectrum, with repetitions discarded. -/
def measuredRootSet (M : Matrix A A ℂ) : Finset ℂ := by
  classical exact M.charpoly.roots.toFinset

theorem Frame.measuredRootSet_eq (F : Frame P) (v : A → ℂ) :
    letI := Classical.decEq ℂ
    measuredRootSet (F.measuredMultiplication v) = Finset.univ.image (F.synth *ᵥ v) := by
  classical
  ext z
  simp [measuredRootSet,F.mem_measuredMultiplication_roots]

/-- A trial can be certified using the measured matrix alone, by counting
its distinct characteristic roots and checking that zero is absent. -/
theorem Frame.measured_separator_test (F : Frame P) (v : A → ℂ) :
    (measuredRootSet (F.measuredMultiplication v)).card = Fintype.card A ∧
      (0 : ℂ) ∉ measuredRootSet (F.measuredMultiplication v) ↔
    Function.Injective (F.synth *ᵥ v) ∧ (∀ x, (F.synth *ᵥ v) x ≠ 0) := by
  classical
  rw [F.measuredRootSet_eq,← Finset.card_univ (α := A),Finset.card_image_iff]
  simp [Function.Injective,Set.InjOn]

/-- In the finite integer search, at least one trial passes the observable
root-count test. All the input coefficients are measured. -/
theorem Frame.exists_measured_separator_trial (F : Frame P) :
    ∃ t : ℕ, t ≤ separatorBound (Fintype.card A) ∧
      (measuredRootSet (F.measuredMultiplication (separatorWeights (t : ℂ)))).card = Fintype.card A ∧
      (0 : ℂ) ∉ measuredRootSet (F.measuredMultiplication (separatorWeights (t : ℂ))) := by
  obtain ⟨t,ht,hne,hinj⟩ := F.exists_finite_separator
  exact ⟨t,ht,(F.measured_separator_test _).2 ⟨hinj,hne⟩⟩

/-- Interpolation directly on the measured root set uses no site labels. -/
def projectorFromMeasuredRoot (M : Matrix A A ℂ) (z : ℂ) : Matrix A A ℂ := by
  classical
  exact Polynomial.aeval M (∏ w ∈ (measuredRootSet M).erase z, C ((z-w)⁻¹) * (X-C w))

theorem Frame.projectorFromMeasuredRoot_eq (F : Frame P) (v : A → ℂ)
    (h : Function.Injective (F.synth *ᵥ v)) (x : A) :
    projectorFromMeasuredRoot (F.measuredMultiplication v) ((F.synth *ᵥ v) x) =
      F.diagonalSites (fun y => if y = x then 1 else 0) := by
  classical
  let values := F.synth *ᵥ v
  let s := measuredRootSet (F.measuredMultiplication v)
  let pol := ∏ w ∈ s.erase (values x), C ((values x-w)⁻¹) * (X-C w)
  change Polynomial.aeval (F.measuredMultiplication v) pol = _
  rw [F.measuredMultiplication_eq,Polynomial.aeval_algHom_apply (F.diagonalSites)]
  congr 1
  funext y
  rw [Polynomial.aeval_pi_apply₂]
  simp only [Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id,pol,
    Polynomial.eval_prod,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X]
  by_cases he : y = x
  · subst y
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro w hw
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hw).1))
  · rw [if_neg he]
    have hm : values y ∈ s := by
      change values y ∈ measuredRootSet (F.measuredMultiplication v)
      rw [F.measuredRootSet_eq]
      exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun hh => he (h hh),hm⟩) (by simp)

/-- The multiplicative unit in measured coordinates is recovered by
applying the inverse trial multiplication matrix to the trial field. -/
theorem Frame.measured_unit_eq (F : Frame P) (v : A → ℂ)
    (h : ∀ x, (F.synth *ᵥ v) x ≠ 0) :
    (F.measuredMultiplication v)⁻¹ *ᵥ v = F.analyze *ᵥ (fun _ => 1) := by
  let values := F.synth *ᵥ v
  have hInv : (F.measuredMultiplication v)⁻¹ = F.diagonalSites (fun x => (values x)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [F.measuredMultiplication_eq,← map_mul]
    have he : (values * fun x => (values x)⁻¹) = 1 := by
      funext x
      exact mul_inv_cancel₀ (h x)
    rw [he,map_one]
  rw [hInv]
  change (F.analyze * diagonal (fun x => (values x)⁻¹) * F.synth) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  congr 1
  funext x
  change (diagonal (fun x => (values x)⁻¹) *ᵥ values) x = 1
  simpa [Matrix.mulVec,dotProduct,diagonal_apply,values] using inv_mul_cancel₀ (h x)

/-- A canonical site vector is normalized by the measured algebra unit.
No normalization of unmeasured eigenvectors is needed. -/
def siteVectorFromMeasuredRoot (M : Matrix A A ℂ) (v : A → ℂ) (z : ℂ) : A → ℂ :=
  projectorFromMeasuredRoot M z *ᵥ (M⁻¹ *ᵥ v)

theorem Frame.siteVectorFromMeasuredRoot_eq (F : Frame P) (v : A → ℂ)
    (hne : ∀ x, (F.synth *ᵥ v) x ≠ 0) (hinj : Function.Injective (F.synth *ᵥ v)) (x : A) :
    siteVectorFromMeasuredRoot (F.measuredMultiplication v) v ((F.synth *ᵥ v) x) =
      F.analyze *ᵥ Pi.single x 1 := by
  rw [siteVectorFromMeasuredRoot,F.projectorFromMeasuredRoot_eq v hinj x,F.measured_unit_eq v hne]
  change ((F.analyze * diagonal (fun y => if y=x then (1:ℂ) else 0) * F.synth) *ᵥ
    (F.analyze *ᵥ (fun _ => 1))) = _
  rw [Matrix.mulVec_mulVec,mul_assoc _ F.synth F.analyze,F.synth_analyze,mul_one,← Matrix.mulVec_mulVec]
  congr 1
  funext y
  simp [Matrix.mulVec,dotProduct,diagonal_apply,Pi.single_apply,eq_comm]

/-- The measured gain matrix in the recovered site vectors has exactly the
entries of the original transition. For any nonzero coordinate of the
left site vector, division yields the corresponding transition entry. -/
theorem Frame.recovered_site_transition (F : Frame P) (v : A → ℂ)
    (hne : ∀ x, (F.synth *ᵥ v) x ≠ 0) (hinj : Function.Injective (F.synth *ᵥ v)) (x y : A) :
    projectorFromMeasuredRoot (F.measuredMultiplication v) ((F.synth *ᵥ v) x) *ᵥ
      (diagonal (fun a => (F.gain a : ℂ)) *ᵥ
        siteVectorFromMeasuredRoot (F.measuredMultiplication v) v ((F.synth *ᵥ v) y)) =
      P x y • siteVectorFromMeasuredRoot (F.measuredMultiplication v) v ((F.synth *ᵥ v) x) := by
  rw [F.projectorFromMeasuredRoot_eq v hinj x,
    F.siteVectorFromMeasuredRoot_eq v hne hinj y,F.siteVectorFromMeasuredRoot_eq v hne hinj x]
  let D : Matrix A A ℂ := diagonal (fun a => (F.gain a : ℂ))
  have hm : D * F.analyze = F.analyze * P := by
    calc
      _ = F.analyze * (F.synth * D * F.analyze) := by
        rw [← mul_assoc,← mul_assoc F.analyze F.synth D,F.analyze_synth,one_mul]
      _ = _ := congrArg (fun M : Matrix A A ℂ => F.analyze * M) F.kernel_eq.symm
  have hvec : D *ᵥ (F.analyze *ᵥ Pi.single y 1) = F.analyze *ᵥ (P *ᵥ Pi.single y 1) := by
    rw [Matrix.mulVec_mulVec _ D F.analyze,hm,← Matrix.mulVec_mulVec]
  change ((F.analyze * diagonal (fun j => if j = x then (1:ℂ) else 0) * F.synth) *ᵥ
    (D *ᵥ (F.analyze *ᵥ Pi.single y 1))) = _
  rw [hvec,Matrix.mulVec_mulVec,mul_assoc _ F.synth F.analyze,F.synth_analyze,mul_one,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_smul]
  congr 1
  rw [Matrix.mulVec_single_one]
  funext j
  by_cases hj : j=x
  · subst j
    simp [Matrix.mulVec,dotProduct,diagonal_apply,Matrix.col]
  · simp [Matrix.mulVec,dotProduct,diagonal_apply,Matrix.col,hj]

theorem Frame.recovered_site_vector_ne_zero (F : Frame P) (v : A → ℂ)
    (hne : ∀ x, (F.synth *ᵥ v) x ≠ 0) (hinj : Function.Injective (F.synth *ᵥ v)) (x : A) :
    siteVectorFromMeasuredRoot (F.measuredMultiplication v) v ((F.synth *ᵥ v) x) ≠ 0 := by
  rw [F.siteVectorFromMeasuredRoot_eq v hne hinj x]
  intro h
  have he := congrArg (fun w : A → ℂ => F.synth *ᵥ w) h
  change F.synth *ᵥ (F.analyze *ᵥ Pi.single x 1) = F.synth *ᵥ 0 at he
  rw [Matrix.mulVec_mulVec,F.synth_analyze,Matrix.one_mulVec,Matrix.mulVec_zero] at he
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun he x)

/-- For every ordered pair of measured roots, a nonzero coordinate of the
first recovered site vector gives the original transition entry by division.
The root labels remain freely permutable. -/
theorem Frame.extract_recovered_site_entry (F : Frame P) (v : A → ℂ)
    (hne : ∀ x, (F.synth *ᵥ v) x ≠ 0) (hinj : Function.Injective (F.synth *ᵥ v)) (x y : A) :
    let M := F.measuredMultiplication v
    let z := (F.synth *ᵥ v) x
    let w := (F.synth *ᵥ v) y
    let a := siteVectorFromMeasuredRoot M v z
    let b := siteVectorFromMeasuredRoot M v w
    let r := projectorFromMeasuredRoot M z *ᵥ (diagonal (fun i => (F.gain i : ℂ)) *ᵥ b)
    ∃ i, a i ≠ 0 ∧ r i / a i = P x y := by
  dsimp only
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (F.recovered_site_vector_ne_zero v hne hinj x)
  refine ⟨i,hi,?_⟩
  have h := congrFun (F.recovered_site_transition v hne hinj x y) i
  simp only [Pi.smul_apply,smul_eq_mul] at h
  rw [h,mul_div_cancel_right₀ _ hi]

end
end MarkovScattering.ChargedSpectrum.Sites
