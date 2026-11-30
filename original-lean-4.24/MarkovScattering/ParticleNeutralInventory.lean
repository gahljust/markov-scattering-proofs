import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic certificates for the normalized central charge moments in
`neutral-generations.md`. The moments are inputs to these certificates.
-/

open scoped BigOperators

namespace MarkovScattering.ParticleNeutralInventory

variable {I : Type*} [Fintype I]

/-- The (n)th power sum of the charges, with occurrence multiplicity. -/
def moment (q : I → ℝ) (n : ℕ) : ℝ := ∑ i, q i ^ n

/-- The number of occurrences of a given charge. -/
noncomputable def occurrences (q : I → ℝ) (a : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => q i = a).card

private theorem each_zero_of_nonnegative_sum_zero (f : I → ℝ)
    (hn : ∀ i, 0 ≤ f i) (h : ∑ i, f i = 0) (i : I) : f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).1 h i (Finset.mem_univ _)

private theorem moment_of_two_charges (q : I → ℝ) {a b : ℝ} (hab : a ≠ b)
    (hq : ∀ i, q i = a ∨ q i = b) (n : ℕ) :
    moment q n = (occurrences q a : ℝ) * a ^ n + (occurrences q b : ℝ) * b ^ n := by
  classical
  unfold moment occurrences
  simp only [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases hq i with h | h
  · simp [h, hab]
  · simp [h, hab.symm]

/-- Equality of fourth and sixth traces for integral coroot readings forces
every individual weight to have coroot value zero or unit magnitude. -/
theorem coroot_certificate (w : I → ℤ)
    (equal : (∑ i, (w i : ℝ)^6) = ∑ i, (w i : ℝ)^4) :
    ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1 := by
  have hn (z : ℤ) : 0 ≤ (z : ℝ)^4 * ((z : ℝ)^2 - 1) := by
    by_cases hz : z = 0
    · simp [hz]
    · apply mul_nonneg (by positivity)
      have hside : z ≤ -1 ∨ 1 ≤ z := by omega
      rcases hside with hl | hr
      · have hl' : (z : ℝ) ≤ -1 := by exact_mod_cast hl
        nlinarith [sq_nonneg ((z : ℝ) + 1)]
      · have hr' : 1 ≤ (z : ℝ) := by exact_mod_cast hr
        nlinarith [sq_nonneg ((z : ℝ) - 1)]
  have heq : (∑ i, (w i : ℝ)^4 * ((w i : ℝ)^2 - 1)) = 0 := by
    calc
      _ = ∑ i, ((w i : ℝ)^6 - (w i : ℝ)^4) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = 0 := by rw [Finset.sum_sub_distrib, equal, sub_self]
  intro i
  rcases mul_eq_zero.mp (each_zero_of_nonnegative_sum_zero _ (fun i => hn (w i)) heq i) with h | h
  · left
    have hz : (w i : ℝ) = 0 := (pow_eq_zero_iff (by decide)).1 h
    exact_mod_cast hz
  · right
    have hprod : ((w i : ℝ) - 1) * ((w i : ℝ) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with hl | hr
    · left
      have he : (w i : ℝ) = 1 := by linarith
      exact_mod_cast he
    · right
      have he : (w i : ℝ) = -1 := by linarith
      exact_mod_cast he

/-- The residual traces determine exactly (k) charge-(+6) singlets, while
singlets of charge zero can have arbitrary multiplicity. -/
theorem singlet_certificate (q : I → ℝ) (k : ℕ)
    (fourth : moment q 4 = 1296 * k)
    (fifth : moment q 5 = 7776 * k)
    (sixth : moment q 6 = 46656 * k) :
    (∀ i, q i = 0 ∨ q i = 6) ∧ occurrences q 6 = k := by
  have hz : (∑ i, q i ^ 4 * (q i - 6) ^ 2) = 0 := by
    calc
      _ = ∑ i, (q i ^ 6 - 12 * q i ^ 5 + 36 * q i ^ 4) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change moment q 6 - 12 * moment q 5 + 36 * moment q 4 = 0
        rw [fourth, fifth, sixth]
        ring
  have hq i : q i = 0 ∨ q i = 6 := by
    rcases mul_eq_zero.mp
      (each_zero_of_nonnegative_sum_zero _ (fun _ => by positivity) hz i) with h | h
    · exact Or.inl ((pow_eq_zero_iff (by decide)).1 h)
    · exact Or.inr (sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).1 h))
  refine ⟨hq, ?_⟩
  have h := moment_of_two_charges q (a := 0) (b := 6) (by norm_num) hq 4
  rw [fourth] at h
  norm_num at h
  have hc : (occurrences q 6 : ℝ) = (k : ℝ) := by linarith
  exact_mod_cast hc


private theorem moment_const {q : I → ℝ} (a : ℝ) (h : ∀ i, q i = a) (n : ℕ) :
    moment q n = (Fintype.card I : ℝ) * a ^ n := by
  simp [moment, h, nsmul_eq_mul]

private theorem charge_eq_of_two_moments (q : I → ℝ) (a : ℝ)
    (first : moment q 1 = (Fintype.card I : ℝ) * a)
    (second : moment q 2 = (Fintype.card I : ℝ) * a ^ 2) :
    ∀ i, q i = a := by
  have hz : (∑ i, (q i - a) ^ 2) = 0 := by
    calc
      _ = ∑ i, (q i ^ 2 - 2 * a * q i ^ 1 + a ^ 2) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change moment q 2 - 2 * a * moment q 1 + (Fintype.card I : ℝ) * a ^ 2 = 0
        rw [first, second]
        ring
  intro i
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).1
    (each_zero_of_nonnegative_sum_zero _ (fun _ => sq_nonneg _) hz i))

private theorem colour_charge_certificate (q : I → ℝ) (k : ℕ) (card : Fintype.card I = 2 * k)
    (first : moment q 1 = -2 * k) (second : moment q 2 = 20 * k)
    (third : moment q 3 = -56 * k) (fourth : moment q 4 = 272 * k) :
    (∀ i, q i = -4 ∨ q i = 2) ∧ occurrences q (-4) = k ∧ occurrences q 2 = k := by
  have hcard : (Fintype.card I : ℝ) = 2 * k := by exact_mod_cast card
  have hz : (∑ i, (q i + 4)^2 * (q i - 2)^2) = 0 := by
    calc
      _ = ∑ i, (q i ^ 4 + 4 * q i ^ 3 - 12 * q i ^ 2 - 32 * q i ^ 1 + 64) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change moment q 4 + 4 * moment q 3 - 12 * moment q 2 -
          32 * moment q 1 + (Fintype.card I : ℝ) * 64 = 0
        rw [first, second, third, fourth, hcard]
        ring
  have hq i : q i = -4 ∨ q i = 2 := by
    rcases mul_eq_zero.mp
      (each_zero_of_nonnegative_sum_zero _ (fun _ => by positivity) hz i) with h | h
    · have he : q i + 4 = 0 := (pow_eq_zero_iff (by decide)).1 h
      left
      linarith
    · exact Or.inr (sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).1 h))
  have h0 := moment_of_two_charges q (a := -4) (b := 2) (by norm_num) hq 0
  have hzero : moment q 0 = (Fintype.card I : ℝ) := by
    simp [moment, nsmul_eq_mul]
  rw [hzero] at h0
  have h1 := moment_of_two_charges q (a := -4) (b := 2) (by norm_num) hq 1
  rw [first] at h1
  norm_num [hcard] at h0 h1
  have ha : (occurrences q (-4) : ℝ) = (k : ℝ) := by linarith
  have hb : (occurrences q 2 : ℝ) = (k : ℝ) := by linarith
  exact ⟨hq, by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- The normalized orientation of a colour triplet, with true for the triplet
and false for the anti-triplet. -/
def orientation (χ : Bool) : ℝ := if χ then 1 else -1

def orientationSum (χ : I → Bool) : ℝ := ∑ i, orientation (χ i)

private theorem orientation_eq_of_extreme_sum (χ : I → Bool) (target : Bool)
    (h : orientationSum χ = (Fintype.card I : ℝ) * orientation target) :
    ∀ i, χ i = target := by
  have hz : (∑ i, (orientation (χ i) - orientation target)^2) = 0 := by
    calc
      _ = ∑ i, (2 - 2 * orientation target * orientation (χ i)) := by
        apply Finset.sum_congr rfl
        intro i _
        cases target <;> cases (χ i) <;> norm_num [orientation]
      _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (Fintype.card I : ℝ) * 2 - 2 * orientation target * orientationSum χ = 0
        rw [h]
        cases target <;> simp [orientation] <;> ring
  intro i
  have hdiff := each_zero_of_nonnegative_sum_zero _ (fun _ => by positivity) hz i
  cases target <;> cases he : (χ i) <;> (try rfl) <;> norm_num [orientation, he] at hdiff

variable {J W C S : Type*} [Fintype J] [Fintype W] [Fintype C] [Fintype S]

/-- Once the coroot spectral bounds have excluded larger irreducibles, the
joint, weak-only, colour-only and singlet summands have this finite inventory. -/
structure Inventory (J W C S : Type*) where
  jointCharge : J → ℝ
  jointOrientation : J → Bool
  weakCharge : W → ℝ
  colourCharge : C → ℝ
  colourOrientation : C → Bool
  singletCharge : S → ℝ

/-- The fully central trace counts each weight of an irreducible. -/
def Inventory.centralMoment (v : Inventory J W C S) (n : ℕ) : ℝ :=
  6 * moment v.jointCharge n + 2 * moment v.weakCharge n +
    3 * moment v.colourCharge n + moment v.singletCharge n

/-- The surviving readings of the neutral-cut protocol on the low-Cartan carrier.
The equalities of sixth and fourth pure coroot moments precede this step. -/
structure Readings (v : Inventory J W C S) (k : ℕ) : Prop where
  weakFourth : 6 * (Fintype.card J : ℝ) + 2 * (Fintype.card W : ℝ) = 8 * k
  colourFourth : 4 * (Fintype.card J : ℝ) + 2 * (Fintype.card C : ℝ) = 8 * k
  mixedFourth : 4 * (Fintype.card J : ℝ) = 4 * k
  weakSquareChargeSquare : 6 * moment v.jointCharge 2 + 2 * moment v.weakCharge 2 = 24 * k
  colourSquareChargeSquare : 4 * moment v.jointCharge 2 + 2 * moment v.colourCharge 2 = 44 * k
  chargeFourth : v.centralMoment 4 = 2280 * k
  mixedFourthCharge : 4 * moment v.jointCharge 1 = 4 * k
  weakSquareOrientedCube : -12 * orientationSum v.jointOrientation = -12 * k
  weakFourthCharge : 6 * moment v.jointCharge 1 + 2 * moment v.weakCharge 1 = 0
  colourFourthCharge : 4 * moment v.jointCharge 1 + 2 * moment v.colourCharge 1 = 0
  colourSquareChargeCube : 4 * moment v.jointCharge 3 + 2 * moment v.colourCharge 3 = -108 * k
  orientedFifth : -60 * orientationSum v.jointOrientation -
    30 * orientationSum v.colourOrientation = 0
  chargeFifth : v.centralMoment 5 = 4320 * k
  mixedFourthChargeSquare : 4 * moment v.jointCharge 2 = 4 * k
  colourSquareChargeFourth : 4 * moment v.jointCharge 4 + 2 * moment v.colourCharge 4 = 548 * k
  chargeSixth : v.centralMoment 6 = 60600 * k

structure Recovered (v : Inventory J W C S) (k : ℕ) : Prop where
  jointCount : Fintype.card J = k
  jointCharge : ∀ i, v.jointCharge i = 1
  jointOrientation : ∀ i, v.jointOrientation i = true
  weakCount : Fintype.card W = k
  weakCharge : ∀ i, v.weakCharge i = -3
  colourCharge : ∀ i, v.colourCharge i = -4 ∨ v.colourCharge i = 2
  colourOrientation : ∀ i, v.colourOrientation i = false
  antiUpCount : occurrences v.colourCharge (-4) = k
  antiDownCount : occurrences v.colourCharge 2 = k
  singletCharge : ∀ i, v.singletCharge i = 0 ∨ v.singletCharge i = 6
  chargedSingletCount : occurrences v.singletCharge 6 = k

/-- Reconstruction at every nonnegative integral multiplicity, with arbitrary
real central charges on the finite carrier. -/
theorem recover_inventory (v : Inventory J W C S) (k : ℕ) (h : Readings v k) :
    Recovered v k := by
  have jcard : (Fintype.card J : ℝ) = k := by linarith [h.mixedFourth]
  have wcard : (Fintype.card W : ℝ) = k := by linarith [h.weakFourth]
  have ccard : (Fintype.card C : ℝ) = 2 * k := by linarith [h.colourFourth]
  have jcharge : ∀ i, v.jointCharge i = 1 := by
    apply charge_eq_of_two_moments
    · simp only [jcard, mul_one]
      linarith [h.mixedFourthCharge]
    · norm_num [jcard]
      linarith [h.mixedFourthChargeSquare]
  have jmom (n : ℕ) : moment v.jointCharge n = k := by
    rw [moment_const 1 jcharge n]
    simp [jcard]
  have jorientation : orientationSum v.jointOrientation = k := by
    linarith [h.weakSquareOrientedCube]
  have horientJ : ∀ i, v.jointOrientation i = true :=
    orientation_eq_of_extreme_sum _ true (by simpa [orientation, jcard] using jorientation)
  have corientation : orientationSum v.colourOrientation = -2 * k := by
    linarith [h.orientedFifth]
  have horientC : ∀ i, v.colourOrientation i = false :=
    orientation_eq_of_extreme_sum _ false (by rw [ccard, orientation]; simp; linarith)
  have wcharge : ∀ i, v.weakCharge i = -3 := by
    apply charge_eq_of_two_moments
    · linarith [h.weakFourthCharge, jmom 1]
    · linarith [h.weakSquareChargeSquare, jmom 2]
  have wmom (n : ℕ) : moment v.weakCharge n = (k : ℝ) * (-3)^n := by
    rw [moment_const (-3) wcharge n, wcard]
  have ⟨ccharge, cminus, cplus⟩ := colour_charge_certificate v.colourCharge k
    (by exact_mod_cast ccard) (by linarith [h.colourFourthCharge, jmom 1])
    (by linarith [h.colourSquareChargeSquare, jmom 2])
    (by linarith [h.colourSquareChargeCube, jmom 3])
    (by linarith [h.colourSquareChargeFourth, jmom 4])
  have cmom (n : ℕ) : moment v.colourCharge n = (k : ℝ) * (-4)^n + (k : ℝ) * 2^n := by
    rw [moment_of_two_charges _ (by norm_num) ccharge n, cminus, cplus]
  have ⟨scharge, snum⟩ := singlet_certificate v.singletCharge k
    (by
      have he := h.chargeFourth
      unfold Inventory.centralMoment at he
      rw [jmom, wmom, cmom] at he
      norm_num at he
      linarith)
    (by
      have he := h.chargeFifth
      unfold Inventory.centralMoment at he
      rw [jmom, wmom, cmom] at he
      norm_num at he
      linarith)
    (by
      have he := h.chargeSixth
      unfold Inventory.centralMoment at he
      rw [jmom, wmom, cmom] at he
      norm_num at he
      linarith)
  exact ⟨by exact_mod_cast jcard, jcharge, horientJ, by exact_mod_cast wcard, wcharge,
    ccharge, horientC, cminus, cplus, scharge, snum⟩

/-- The maximum coroot witnesses for a weak highest weight (a) and
colour highest weight ((p,s)) have values (a) and (p+s), respectively.
Given those witnesses and the fourth/sixth readings, the only possible
labels are weak (0,1) and colour ((0,0),(1,0),(0,1)). -/
theorem highest_weight_labels {A : Type*} (w c : I → ℤ) (weak colourFirst colourSecond : A → ℕ)
    (weakEqual : (∑ i, (w i : ℝ)^6) = ∑ i, (w i : ℝ)^4)
    (colourEqual : (∑ i, (c i : ℝ)^6) = ∑ i, (c i : ℝ)^4)
    (weakWitness : ∀ a, ∃ i, w i = weak a)
    (colourWitness : ∀ a, ∃ i, c i = colourFirst a + colourSecond a) (a : A) :
    (weak a = 0 ∨ weak a = 1) ∧
      (colourFirst a = 0 ∧ colourSecond a = 0 ∨
       colourFirst a = 1 ∧ colourSecond a = 0 ∨
       colourFirst a = 0 ∧ colourSecond a = 1) := by
  obtain ⟨i, hi⟩ := weakWitness a
  obtain ⟨j, hj⟩ := colourWitness a
  have hw := coroot_certificate w weakEqual i
  have hc := coroot_certificate c colourEqual j
  omega

/-- Integer charges of the fourth- and fifth-moment alias at three generations.
Each listed pair gives a charge and its occurrence multiplicity. -/
def threeGenerationAlias : List (ℤ × ℕ) :=
  [(1, 4), (-1, 8), (2, 5), (-2, 4), (3, 1), (5, 2), (7, 1)]

def listedMoment (charges : List (ℤ × ℕ)) (n : ℕ) : ℤ :=
  (charges.map fun (q, multiplicity) => (multiplicity : ℤ) * q ^ n).sum

/-- Replacing the three charge-(+6) singlets by this integer inventory
leaves their full degree-four and degree-five trace data unchanged and
changes the sixth trace. All noncentral axes vanish on these singlets. -/
theorem three_generations_four_five_alias :
    listedMoment threeGenerationAlias 4 = listedMoment [(6, 3)] 4 ∧
    listedMoment threeGenerationAlias 5 = listedMoment [(6, 3)] 5 ∧
    listedMoment threeGenerationAlias 6 = 150216 ∧ listedMoment [(6, 3)] 6 = 139968 := by
  decide

/-- A monomial trace on central singlets vanishes as soon as any of the
three simple-factor axes occurs. -/
def listedSingletTrace (charges : List (ℤ × ℕ)) (a b c d : ℕ) : ℤ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then listedMoment charges d else 0

/-- The same alternate inventory matches every mixed monomial of degree
four or five on the four Cartan axes, because only the singlets change. -/
theorem three_generations_all_four_five_monomials_alias (a b c d : ℕ)
    (degree : a + b + c + d = 4 ∨ a + b + c + d = 5) :
    listedSingletTrace threeGenerationAlias a b c d = listedSingletTrace [(6, 3)] a b c d := by
  by_cases h : a = 0 ∧ b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Nat.zero_add] at degree
    rcases degree with rfl | rfl
    · exact three_generations_four_five_alias.1
    · exact three_generations_four_five_alias.2.1
  · simp only [listedSingletTrace, if_neg h]

end MarkovScattering.ParticleNeutralInventory
