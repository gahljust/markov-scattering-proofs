import MarkovScattering.GraphMomentumFourier
import MarkovScattering.GraphMomentumProbability

/-! Exact recognition of the spectra of translation walks on a known finite
abelian group. The character labels are part of the observing protocol. -/

namespace MarkovScattering.ChargedSpectrum.Walk
noncomputable section
open GraphMomentum
open scoped ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G]
abbrev Mode (G : Type*) [AddCommGroup G] := AddChar G ℂ

def gain (p : G → ℂ) (χ : Mode G) : ℂ := ∑ x, p x * χ x

def invert (a : Mode G → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ, a χ * χ (-x)

theorem invert_gain (p : G → ℂ) (x : G) : invert (gain p) x = p x := by
  classical
  unfold invert gain
  simp_rw [Finset.sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,AddChar.sum_apply_eq_ite]
  simp [← sub_eq_add_neg,sub_eq_zero,mul_ite]
  field_simp

theorem gain_invert (a : Mode G → ℂ) (χ : Mode G) : gain (invert a) χ = a χ := by
  classical
  have he (ψ : Mode G) (x : G) : a ψ * ψ (-x) * χ x = a ψ * (χ-ψ) x := by
    rw [AddChar.sub_apply]
    ring
  have expand : gain (invert a) χ =
      (Fintype.card G : ℂ)⁻¹ * ∑ x, ∑ ψ : Mode G, (a ψ * ψ (-x)) * χ x := by
    simp only [gain,invert,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [expand]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,AddChar.sum_eq_ite]
  simp [sub_eq_zero,mul_ite]
  field_simp

/-- The kernel is determined by the distribution of a single increment. -/
def kernel (p : G → ℝ) (x y : G) := p (y-x)

theorem stochastic {p : G → ℝ} (hp : p ∈ stdSimplex ℝ G) :
    kernel p ∈ ZeroOneHull.rowStochastic G G := by
  refine ⟨fun _ _ => hp.1 _,?_⟩
  intro x
  exact ((Equiv.subRight x).sum_comp p).trans hp.2

theorem mode_eigenvalue (p : G → ℝ) (χ : Mode G) (x : G) :
    (∑ y, (kernel p x y : ℂ) * χ y) = gain (fun g => (p g : ℂ)) χ * χ x := by
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun y => (kernel p x y : ℂ)*χ y)]
  simp [kernel,gain,AddChar.map_add_eq_mul,Finset.sum_mul,mul_assoc]

theorem gain_zero (p : G → ℂ) : gain p 0 = ∑ g, p g := by simp [gain]

theorem gain_even {p : G → ℂ} (h : ∀ x, p (-x) = p x) (χ : Mode G) : gain p (-χ) = gain p χ := by
  unfold gain
  rw [← Equiv.sum_comp (Equiv.neg G) (fun g => p g * (-χ) g)]
  simp [h,AddChar.neg_apply]

theorem invert_even {a : Mode G → ℂ} (h : ∀ χ, a (-χ) = a χ) (x : G) : invert a (-x) = invert a x := by
  unfold invert
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Mode G)) (fun χ => a χ * χ (- -x))]
  simp [h,AddChar.neg_apply]

theorem gain_conj (p : G → ℝ) (χ : Mode G) :
    conj (gain (fun x => (p x : ℂ)) χ) = gain (fun x => (p x : ℂ)) (-χ) := by
  unfold gain
  simp only [map_sum,map_mul,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro x _
  rw [AddChar.neg_apply', Complex.inv_eq_conj (χ.norm_apply x)]

theorem gain_real_of_even {p : G → ℝ} (h : ∀ x, p (-x) = p x) (χ : Mode G) :
    ((gain (fun x => (p x : ℂ)) χ).re : ℂ) = gain (fun x => (p x : ℂ)) χ := by
  apply Complex.conj_eq_iff_re.mp
  exact (gain_conj p χ).trans (gain_even (p := fun x => (p x : ℂ)) (fun x => congrArg Complex.ofReal (h x)) χ)

/-- The inverse-character readings are probabilities exactly under this
finite test. It also gives uniqueness of the entire labelled transition law. -/
theorem unique_walk_iff (a : Mode G → ℂ) :
    (∃! p : G → ℝ, p ∈ stdSimplex ℝ G ∧ gain (fun x => (p x : ℂ)) = a) ↔
      a 0 = 1 ∧ ∀ x, (invert a x).im = 0 ∧ 0 ≤ (invert a x).re := by
  constructor
  · rintro ⟨p,⟨hp,rfl⟩,_⟩
    refine ⟨?_,fun x => ?_⟩
    · rw [gain_zero,← Complex.ofReal_sum,hp.2,Complex.ofReal_one]
    · simpa only [invert_gain,Complex.ofReal_im,Complex.ofReal_re] using
        (show (0:ℝ) = 0 ∧ 0 ≤ p x from ⟨rfl,hp.1 x⟩)
  · rintro ⟨hn,ht⟩
    let p (x : G) := (invert a x).re
    have he : (fun x => (p x : ℂ)) = invert a := by
      funext x
      apply Complex.ext
      · rfl
      · exact (ht x).1.symm
    have hg : gain (fun x => (p x : ℂ)) = a := he ▸ funext (gain_invert a)
    have hs : ∑ x, p x = 1 := by
      have hv := (congrFun hg 0).trans hn
      rw [gain_zero,← Complex.ofReal_sum] at hv
      exact_mod_cast hv
    refine ⟨p,⟨⟨fun x => (ht x).2, hs⟩,hg⟩,?_⟩
    rintro w ⟨_,hw⟩
    funext x
    have h := congrArg (fun F => (invert F x).re) hw
    simpa only [invert_gain,Complex.ofReal_re,p] using h

def massSquared (offset scale : ℝ) (p : G → ℝ) (χ : Mode G) : ℝ :=
  offset + scale * (1 - (gain (fun x => (p x : ℂ)) χ).re)

def requiredGain (offset scale : ℝ) (μ : Mode G → ℝ) (χ : Mode G) : ℂ :=
  ((1-(μ χ-offset)/scale : ℝ) : ℂ)

theorem mass_in_interval (offset : ℝ) {scale : ℝ} (hs : 0 ≤ scale) {p : G → ℝ}
    (hp : p ∈ stdSimplex ℝ G) (χ : Mode G) :
    offset ≤ massSquared offset scale p χ ∧ massSquared offset scale p χ ≤ offset + 2*scale := by
  have hn : ‖gain (fun x => (p x : ℂ)) χ‖ ≤ 1 := by
    calc
      _ ≤ ∑ x, ‖(p x : ℂ)*χ x‖ := norm_sum_le _ _
      _ = ∑ x, p x := Finset.sum_congr rfl fun x _ => by
        rw [norm_mul,χ.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp.1 x)]
      _ = 1 := hp.2
  have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
  unfold massSquared
  constructor
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr hh.2)]
  · nlinarith [mul_nonneg hs (show 0 ≤ 1 + (gain (fun x => (p x : ℂ)) χ).re by linarith [hh.1])]

/-- After fixing the offset and a positive scale, a labelled mass spectrum
gives at most one symmetric translation walk. The inverse test is sufficient
as well as necessary. -/
theorem mass_spectrum_iff (offset : ℝ) {scale : ℝ} (hs : 0 < scale) (μ : Mode G → ℝ) :
    (∃! p : G → ℝ, p ∈ stdSimplex ℝ G ∧ (∀ x, p (-x) = p x) ∧ massSquared offset scale p = μ) ↔
      μ 0 = offset ∧ (∀ χ, μ (-χ) = μ χ) ∧
      ∀ x, (invert (requiredGain offset scale μ) x).im = 0 ∧ 0 ≤ (invert (requiredGain offset scale μ) x).re := by
  let a := requiredGain offset scale μ
  have transform {p : G → ℝ} (even : ∀ x, p (-x) = p x) (mass : massSquared offset scale p = μ) :
      gain (fun x => (p x : ℂ)) = a := by
    funext χ
    rw [← gain_real_of_even even χ]
    apply congrArg Complex.ofReal
    have he := congrFun mass χ
    change offset + scale * _ = μ χ at he
    change _ = 1-(μ χ-offset)/scale
    field_simp [hs.ne']
    linarith
  constructor
  · rintro ⟨p,⟨hp,heven,hm⟩,_⟩
    have e := transform heven hm
    have key (x : G) : invert a x = (p x : ℂ) := by rw [← e,invert_gain]
    refine ⟨?_,?_,fun x => ?_⟩
    · rw [← hm]
      simp [massSquared,gain_zero,← Complex.ofReal_sum,hp.2]
    · intro χ
      rw [← hm]
      simp only [massSquared,gain_even (p := fun x => (p x : ℂ)) (fun x => congrArg Complex.ofReal (heven x))]
    · change (invert a x).im = 0 ∧ 0 ≤ (invert a x).re
      rw [key]
      exact ⟨rfl,hp.1 x⟩
  · rintro ⟨hm0,heven,hprob⟩
    have ha : a 0 = 1 := by simp [a,requiredGain,hm0]
    obtain ⟨p,⟨hp,hg⟩,unique⟩ := (unique_walk_iff a).mpr ⟨ha,hprob⟩
    have even (x : G) : p (-x) = p x := by
      have hh := invert_even (a := a) (fun χ => by simp [a,requiredGain,heven]) x
      rw [← hg,invert_gain,invert_gain] at hh
      exact_mod_cast hh
    have hm : massSquared offset scale p = μ := by
      funext χ
      simp only [massSquared,hg,a,requiredGain,Complex.ofReal_re]
      field_simp [hs.ne']
      ring
    exact ⟨p,⟨hp,even,hm⟩,fun w ⟨hw,ev,mw⟩ => unique w ⟨hw,transform ev mw⟩⟩

/-- A uniformly chosen site shared at a cubic interaction gives exactly
unit strength to the uniquely conserved output character. -/
theorem shared_site_vertex (a b c : Mode G) [DecidableEq (Mode G)] :
    (∑ x : G, a x * b x * c (-x)) / (Fintype.card G : ℂ) = if a+b=c then 1 else 0 := by
  have he (x : G) : a x * b x * c (-x) = (a+b-c) x := rfl
  simp only [he,AddChar.sum_eq_ite,sub_eq_zero]
  split <;> simp [Fintype.card_ne_zero]

end
end MarkovScattering.ChargedSpectrum.Walk
