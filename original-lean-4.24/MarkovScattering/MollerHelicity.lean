import MarkovScattering.MollerSpinors
import MarkovScattering.MollerObservables

/-! Helicity amplitudes of massless electron-electron scattering.

Each leg carries a two-spinor `l` whose four-vector `p l = l† σ l` is `2 ×` the physical
momentum (the normalisation `|λ|² = 2E`, so that the current of a leg with itself is `2 p`).
A leg of helicity `+` (`true`) enters the Dirac current through `l` and the matrices `σ^μ`;
a leg of helicity `-` (`false`) enters through its conjugate spinor `(l̄₂, -l̄₁)`, which has the
same four-vector `l† σ l` when contracted with `σ̄^μ = (1, -σ⃗)`.  The vector current between
two legs is `a† σ^μ b` when both have helicity `+`, `a† σ̄^μ b` (conjugate spinors) when both
have helicity `-`, and it is defined to be zero between legs of opposite helicity: this is the
chirality selection rule of the massless Dirac current.  The amplitude at unit coupling is
`M = (J₃₁ · J₄₂)/t - (J₄₁ · J₃₂)/u` with the Minkowski contraction of complex four-vectors,
where `t`, `u` are the physical invariants, namely `mandT / 4`, `mandU / 4` (the four-vectors of
the spinors are twice the physical momenta).

The file proves the two contraction identities given by Pauli completeness, then the table of
the sixteen amplitudes for four conserved legs: for four legs of one helicity `|M|` is twice the
return odds of the chain at rates `-t`, `-u`; for the two mixed classes `|M|` is twice a word
ratio of the chain; the ten other configurations give `M = 0`. -/

namespace MarkovScattering.MollerHelicity

open MarkovScattering.MollerSpinors MarkovScattering.MollerObservables

noncomputable section

/-- The matrices `σ̄^μ = (1, -σ⃗)`. -/
def sigmaBar (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := if μ = 0 then sigma 0 else -sigma μ

/-- The complex number `a† σ̄^μ b`. -/
def formBar (a b : Spinor) (μ : Fin 4) : ℂ := star a ⬝ᵥ (sigmaBar μ).mulVec b

/-- The Minkowski contraction of two complex four-vectors, signature `(+,-,-,-)`. -/
def dotC (v w : Fin 4 → ℂ) : ℂ := ∑ μ, (metric μ : ℂ) * v μ * w μ

/-- The conjugate spinor `(l̄₂, -l̄₁)`. -/
def conjSpinor (l : Spinor) : Spinor := ![star (l 1), -star (l 0)]

/-- The vector current `ū_a γ^μ u_b` between two massless legs of helicities `ha`, `hb`
(`true` for `+`), written through the momentum spinors `a`, `b`.  It vanishes between legs of
opposite helicity (chirality selection rule). -/
def current (ha hb : Bool) (a b : Spinor) : Fin 4 → ℂ := fun μ =>
  if ha = hb then (if ha then form a b μ else formBar (conjSpinor a) (conjSpinor b) μ) else 0

/-- The amplitude `(J₃₁ · J₄₂)/t - (J₄₁ · J₃₂)/u` at unit coupling, with helicities `h₁..h₄`,
momentum spinors `l₁..l₄` and invariants `t`, `u`. -/
def amp (t u : ℝ) (h₁ h₂ h₃ h₄ : Bool) (l₁ l₂ l₃ l₄ : Spinor) : ℂ :=
  dotC (current h₃ h₁ l₃ l₁) (current h₄ h₂ l₄ l₂) / t -
    dotC (current h₄ h₁ l₄ l₁) (current h₃ h₂ l₃ l₂) / u

lemma sigmaBar_zero : sigmaBar 0 = sigma 0 := by simp [sigmaBar]
lemma sigmaBar_ne (μ : Fin 4) (h : μ ≠ 0) : sigmaBar μ = -sigma μ := by simp [sigmaBar, h]

lemma formBar_zero (a b : Spinor) : formBar a b 0 = form a b 0 := by
  simp [formBar, form, sigmaBar_zero]

lemma formBar_one (a b : Spinor) : formBar a b 1 = -form a b 1 := by
  simp [formBar, form, sigmaBar_ne 1 (by decide), Matrix.neg_mulVec]

lemma formBar_two (a b : Spinor) : formBar a b 2 = -form a b 2 := by
  simp [formBar, form, sigmaBar_ne 2 (by decide), Matrix.neg_mulVec]

lemma formBar_three (a b : Spinor) : formBar a b 3 = -form a b 3 := by
  simp [formBar, form, sigmaBar_ne 3 (by decide), Matrix.neg_mulVec]

lemma dotC_comm (v w : Fin 4 → ℂ) : dotC v w = dotC w v := by
  simp only [dotC]; exact Finset.sum_congr rfl fun μ _ => by ring

lemma dotC_zero_left (w : Fin 4 → ℂ) : dotC 0 w = 0 := by simp [dotC]
lemma dotC_zero_right (w : Fin 4 → ℂ) : dotC w 0 = 0 := by simp [dotC]

/-- Fierz identity (F1), from completeness: `(a†σ^μ b)(c†σ_μ d) = 2 \bar ε(a,c) ε(b,d)`. -/
theorem dotC_form_form (a b c d : Spinor) :
    dotC (form a b) (form c d) = 2 * star (eps a c) * eps b d := by
  simp only [dotC, Fin.sum_univ_four, metric, form_zero, form_one, form_two, form_three, eps,
    Complex.star_def]
  simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The same contraction for `σ̄`: `(a†σ̄^μ b)(c†σ̄_μ d) = 2 \bar ε(a,c) ε(b,d)`. -/
theorem dotC_formBar_formBar (a b c d : Spinor) :
    dotC (formBar a b) (formBar c d) = 2 * star (eps a c) * eps b d := by
  rw [← dotC_form_form]
  simp only [dotC, Fin.sum_univ_four, formBar_zero, formBar_one, formBar_two, formBar_three]
  ring

/-- Fierz identity (F2), from completeness: `(a†σ^μ b)(c†σ̄_μ d) = 2 (a†d)(c†b)`. -/
theorem dotC_form_formBar (a b c d : Spinor) :
    dotC (form a b) (formBar c d) = 2 * form a d 0 * form c b 0 := by
  simp only [dotC, Fin.sum_univ_four, metric, formBar_zero, formBar_one, formBar_two,
    formBar_three, form_zero, form_one, form_two, form_three, Complex.star_def]
  simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- (F2) with the two factors exchanged. -/
theorem dotC_formBar_form (a b c d : Spinor) :
    dotC (formBar a b) (form c d) = 2 * form c b 0 * form a d 0 := by
  rw [dotC_comm, dotC_form_formBar]

/-! ### Pairings with conjugate spinors -/

lemma form_zero_conj_right (a b : Spinor) : form a (conjSpinor b) 0 = star (eps a b) := by
  simp [form_zero, conjSpinor, eps]; ring

lemma form_zero_conj_left (a b : Spinor) : form (conjSpinor a) b 0 = -eps a b := by
  simp [form_zero, conjSpinor, eps]; ring

lemma eps_swap (a b : Spinor) : eps b a = -eps a b := by simp [eps]; ring

lemma eps_conj_conj (a b : Spinor) : eps (conjSpinor a) (conjSpinor b) = star (eps a b) := by
  simp [eps, conjSpinor]; ring

lemma norm_eps_swap (a b : Spinor) : ‖eps b a‖ = ‖eps a b‖ := by rw [eps_swap, norm_neg]

lemma norm_eps_sq (a b : Spinor) : ‖eps a b‖ ^ 2 = Complex.normSq (eps a b) := Complex.sq_norm _

lemma norm_pair {x y : ℂ} {r : ℝ} (hx : ‖x‖ ^ 2 = r) (hy : ‖y‖ ^ 2 = r) : ‖x‖ * ‖y‖ = r := by
  have : ‖x‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hx.trans hy.symm)
  rw [← this, ← sq, hx]

lemma norm_two_mul (z w : ℂ) : ‖2 * z * w‖ = 2 * (‖z‖ * ‖w‖) := by
  simp; ring

lemma norm_div_real (A : ℂ) (t : ℝ) : ‖A / (t : ℂ)‖ = ‖A‖ / |t| := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]

/-! ### The table of the sixteen amplitudes -/

section Table

variable {l₁ l₂ l₃ l₄ : Spinor}

/-- The physical invariants: the spinor four-vectors are twice the physical momenta. -/
def tPhys (l₁ l₃ : Spinor) : ℝ := mandT l₁ l₃ / 4
/-- The physical invariant `u`. -/
def uPhys (l₁ l₄ : Spinor) : ℝ := mandU l₁ l₄ / 4
/-- The physical invariant `s`. -/
def sPhys (l₁ l₂ : Spinor) : ℝ := mandS l₁ l₂ / 4

lemma sPhys_eq (h : Conserved l₁ l₂ l₃ l₄) :
    sPhys l₁ l₂ = -(tPhys l₁ l₃ + uPhys l₁ l₄) := by
  have := mand_sum h
  simp only [sPhys, tPhys, uPhys]; linarith

lemma sq_12 : ‖eps l₁ l₂‖ ^ 2 = sPhys l₁ l₂ := by
  rw [norm_eps_sq, sPhys, mandS_eq]; ring
lemma sq_34 (h : Conserved l₁ l₂ l₃ l₄) : ‖eps l₃ l₄‖ ^ 2 = sPhys l₁ l₂ := by
  rw [norm_eps_sq, sPhys, mandS_eq_34 h]; ring
lemma sq_13 : ‖eps l₁ l₃‖ ^ 2 = -tPhys l₁ l₃ := by
  have := neg_mandT_eq (l₁ := l₁) (l₃ := l₃)
  rw [norm_eps_sq, tPhys]; linarith
lemma sq_24 (h : Conserved l₁ l₂ l₃ l₄) : ‖eps l₂ l₄‖ ^ 2 = -tPhys l₁ l₃ := by
  have := neg_mandT_eq_24 h
  rw [norm_eps_sq, tPhys]; linarith
lemma sq_14 : ‖eps l₁ l₄‖ ^ 2 = -uPhys l₁ l₄ := by
  have := neg_mandU_eq (l₁ := l₁) (l₄ := l₄)
  rw [norm_eps_sq, uPhys]; linarith
lemma sq_23 (h : Conserved l₁ l₂ l₃ l₄) : ‖eps l₂ l₃‖ ^ 2 = -uPhys l₁ l₄ := by
  have := neg_mandU_eq_23 h
  rw [norm_eps_sq, uPhys]; linarith

lemma current_true (a b : Spinor) : current true true a b = form a b := by
  funext μ; simp [current]

lemma current_false (a b : Spinor) :
    current false false a b = formBar (conjSpinor a) (conjSpinor b) := by
  funext μ; simp [current]

lemma current_ne {ha hb : Bool} (h : ha ≠ hb) (a b : Spinor) : current ha hb a b = 0 := by
  funext μ; simp [current, h]

/-- The ten configurations in which neither word is allowed: the amplitude vanishes
(chirality selection rule). -/
theorem amp_eq_zero {t u : ℝ} {h₁ h₂ h₃ h₄ : Bool}
    (hA : ¬(h₃ = h₁ ∧ h₄ = h₂)) (hB : ¬(h₄ = h₁ ∧ h₃ = h₂)) :
    amp t u h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ = 0 := by
  have e1 : dotC (current h₃ h₁ l₃ l₁) (current h₄ h₂ l₄ l₂) = 0 := by
    by_cases a : h₃ = h₁
    · have : h₄ ≠ h₂ := fun b => hA ⟨a, b⟩
      rw [current_ne this, dotC_zero_right]
    · rw [current_ne a, dotC_zero_left]
  have e2 : dotC (current h₄ h₁ l₄ l₁) (current h₃ h₂ l₃ l₂) = 0 := by
    by_cases a : h₄ = h₁
    · have : h₃ ≠ h₂ := fun b => hB ⟨a, b⟩
      rw [current_ne this, dotC_zero_right]
    · rw [current_ne a, dotC_zero_left]
  simp [amp, e1, e2]

lemma norm_equal_core {X : ℂ} {t u : ℝ} (ht : t < 0) (hu : u < 0)
    (hX : ‖X‖ = 2 * (-(t + u))) :
    ‖X / (t : ℂ) - (-X) / (u : ℂ)‖ = 2 * returnOdds (-t) (-u) := by
  have e : X / (t : ℂ) - (-X) / (u : ℂ) = X * ((t + u : ℝ) / (t * u : ℝ) : ℝ) := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne
    have : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne
    push_cast; field_simp; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, hX,
    returnOdds_eq (s := -(t + u)) (by ring) ht hu]
  have hp : 0 < t * u := mul_pos_of_neg_of_neg ht hu
  rw [abs_div, abs_of_neg (by linarith : t + u < 0), abs_of_pos hp]
  field_simp

/-- Theorem 2(b), equal helicities: for four legs of one helicity, `|M|` is twice the return
odds of the chain at rates `-t`, `-u` (the paper's `2 s²/(t u)`). -/
theorem norm_amp_equal (h : Conserved l₁ l₂ l₃ l₄) (ht : mandT l₁ l₃ ≠ 0) (hu : mandU l₁ l₄ ≠ 0)
    {h₁ h₂ h₃ h₄ : Bool} (h2 : h₂ = h₁) (h3 : h₃ = h₁) (h4 : h₄ = h₁) :
    ‖amp (tPhys l₁ l₃) (uPhys l₁ l₄) h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄‖ =
      2 * returnOdds (-tPhys l₁ l₃) (-uPhys l₁ l₄) := by
  subst h2 h3 h4
  have tn : tPhys l₁ l₃ < 0 := by
    have := mandT_nonpos (l₁ := l₁) (l₃ := l₃)
    have : mandT l₁ l₃ < 0 := lt_of_le_of_ne this ht
    simp only [tPhys]; linarith
  have un : uPhys l₁ l₄ < 0 := by
    have := mandU_nonpos (l₁ := l₁) (l₄ := l₄)
    have : mandU l₁ l₄ < 0 := lt_of_le_of_ne this hu
    simp only [uPhys]; linarith
  have key : ‖eps l₃ l₄‖ * ‖eps l₁ l₂‖ = sPhys l₁ l₂ := norm_pair (sq_34 h) sq_12
  have hsp := sPhys_eq h
  have swap : eps l₄ l₃ = -eps l₃ l₄ := eps_swap _ _
  cases h₄
  · -- helicity `-`
    simp only [amp, current_false, dotC_formBar_formBar, eps_conj_conj, star_star, swap]
    have := norm_equal_core (X := 2 * eps l₃ l₄ * star (eps l₁ l₂)) tn un
      (by rw [norm_two_mul, norm_star, key, hsp])
    rw [← this]; congr 2; ring
  · simp only [amp, current_true, dotC_form_form, swap]
    have := norm_equal_core (X := 2 * star (eps l₃ l₄) * eps l₁ l₂) tn un
      (by rw [norm_two_mul, norm_star, key, hsp])
    rw [← this]; congr 2; simp only [star_neg]; ring

lemma norm_amp_core {A : ℂ} {t r : ℝ} (ht : t ≤ 0) (hA : ‖A‖ = 2 * r) :
    ‖A / (t : ℂ)‖ = 2 * (r / -t) := by
  rw [norm_div_real, hA, abs_of_nonpos ht]; ring

/-- Theorem 2(b), first mixed class: legs 3 and 1 share a helicity, 4 and 2 share the other.
Then `|M| = 2 u/t`, twice the word ratio of the chain (`y₂/y₁`, the ratio of the weights of
the words `(1)` and `(2)`). -/
theorem norm_amp_word_one (h : Conserved l₁ l₂ l₃ l₄)
    {h₁ h₂ h₃ h₄ : Bool} (h3 : h₃ = h₁) (h4 : h₄ = h₂) (h12 : h₁ ≠ h₂) :
    ‖amp (tPhys l₁ l₃) (uPhys l₁ l₄) h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄‖ =
      2 * wordRatio (-uPhys l₁ l₄) (-tPhys l₁ l₃) := by
  subst h3 h4
  have key : ‖eps l₃ l₂‖ * ‖eps l₄ l₁‖ = -uPhys l₁ l₄ :=
    norm_pair (by rw [norm_eps_swap, sq_23 h]) (by rw [norm_eps_swap, sq_14])
  have tn : tPhys l₁ l₃ ≤ 0 := by
    have := mandT_nonpos (l₁ := l₁) (l₃ := l₃); simp only [tPhys]; linarith
  cases h₃ <;> cases h₄ <;> simp at h12
  · simp only [amp, current_false, current_true, current_ne (by decide : true ≠ false),
      dotC_zero_left, zero_div, sub_zero, dotC_formBar_form, form_zero_conj_right,
      form_zero_conj_left]
    rw [norm_amp_core tn (r := -uPhys l₁ l₄)
      (by rw [mul_neg, norm_neg, norm_two_mul, norm_star, mul_comm ‖eps l₄ l₁‖, key])]
    rfl
  · simp only [amp, current_false, current_true, current_ne (by decide : false ≠ true),
      dotC_zero_left, zero_div, sub_zero, dotC_form_formBar, form_zero_conj_right,
      form_zero_conj_left]
    rw [norm_amp_core tn (r := -uPhys l₁ l₄)
      (by rw [mul_neg, norm_neg, norm_two_mul, norm_star, key])]
    rfl

/-- Theorem 2(b), second mixed class: legs 4 and 1 share a helicity, 3 and 2 the other.
Then `|M| = 2 t/u`, twice the word ratio `y₁/y₂` of the chain. -/
theorem norm_amp_word_two (h : Conserved l₁ l₂ l₃ l₄)
    {h₁ h₂ h₃ h₄ : Bool} (h4 : h₄ = h₁) (h3 : h₃ = h₂) (h12 : h₁ ≠ h₂) :
    ‖amp (tPhys l₁ l₃) (uPhys l₁ l₄) h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄‖ =
      2 * wordRatio (-tPhys l₁ l₃) (-uPhys l₁ l₄) := by
  subst h4 h3
  have key : ‖eps l₄ l₂‖ * ‖eps l₃ l₁‖ = -tPhys l₁ l₃ :=
    norm_pair (by rw [norm_eps_swap, sq_24 h]) (by rw [norm_eps_swap, sq_13])
  have un : uPhys l₁ l₄ ≤ 0 := by
    have := mandU_nonpos (l₁ := l₁) (l₄ := l₄); simp only [uPhys]; linarith
  cases h₄ <;> cases h₃ <;> simp at h12
  · simp only [amp, current_false, current_true, current_ne (by decide : true ≠ false),
      dotC_zero_left, zero_div, zero_sub, dotC_formBar_form, form_zero_conj_right,
      form_zero_conj_left]
    rw [norm_neg, norm_amp_core un (r := -tPhys l₁ l₃)
      (by rw [mul_neg, norm_neg, norm_two_mul, norm_star, mul_comm ‖eps l₃ l₁‖, key])]
    rfl
  · simp only [amp, current_false, current_true, current_ne (by decide : false ≠ true),
      dotC_zero_left, zero_div, zero_sub, dotC_form_formBar, form_zero_conj_right,
      form_zero_conj_left]
    rw [norm_neg, norm_amp_core un (r := -tPhys l₁ l₃)
      (by rw [mul_neg, norm_neg, norm_two_mul, norm_star, key])]
    rfl

end Table

end

end MarkovScattering.MollerHelicity
