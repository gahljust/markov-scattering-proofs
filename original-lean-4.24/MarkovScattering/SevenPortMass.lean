import MarkovScattering.SevenPortClifford
import MarkovScattering.SevenPortMatter
import MarkovScattering.ParticleD5

/-!
Part A. In the port representation of `SevenPortClifford`, let `M` be a port and let
`G4 = raise M - lower M`. For an amplitude `(vp, vm)` that vanishes on port `M`, `D vp vm`
anticommutes with `G4` and `G4 * G4 = -1`. If `f` is a function of the states that does not
depend on port `M` and on every port where the amplitude is nonzero, then multiplication by
`f` commutes with `G4` and with `D vp vm`, and
`(D vp vm + G4 * mulf f)^2 = Q vp vm • 1 - mulf f * mulf f`,
which is the shell defect state by state with its own value of `f`. For constant `f` this is
the single-amplitude mass term.

Part B. On the five-port sign vectors of `ParticleD5`, the complement (the simultaneous flip
of all five ports) reverses the electric charge, so it conserves the charge exactly on the
neutral vectors. These are exactly four: the colour signs and the charged weak sign all equal,
the neutral weak sign free. The complement acts only among these four and changes three times
the baryon-minus-lepton reading by six.
-/

namespace MarkovScattering.SevenPortMass

open MarkovScattering.SevenPortClifford MarkovScattering.SevenPortMatter MarkovScattering.ParticleD5

section PartA

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplication of a coefficient function by `f`, state by state. -/
def mulf (f : (Fin n → Bool) → R) : Module.End R ((Fin n → Bool) → R) where
  toFun g := fun x => f x * g x
  map_add' g h := by ext x; simp [mul_add]
  map_smul' c g := by ext x; simp [mul_left_comm]

/-- The function `f` does not depend on port `A`. -/
def Indep (f : (Fin n → Bool) → R) (A : Fin n) : Prop :=
  ∀ (x : Fin n → Bool) (b : Bool), f (Function.update x A b) = f x

/-- The operator `raise M - lower M`. -/
def G4 (M : Fin n) : Module.End R ((Fin n → Bool) → R) := raise M - lower M

lemma mulf_raise {f : (Fin n → Bool) → R} {A : Fin n} (h : Indep f A) :
    mulf f * raise A = raise A * mulf f := by
  ext g y
  simp only [Module.End.mul_apply, mulf, raise_apply, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · rw [h]; ring
  · simp

lemma mulf_lower {f : (Fin n → Bool) → R} {A : Fin n} (h : Indep f A) :
    mulf f * lower A = lower A * mulf f := by
  ext g y
  simp only [Module.End.mul_apply, mulf, lower_apply, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · rw [h]; ring
  · simp

/-- S14: multiplication by `f` commutes with `G4` when `f` does not depend on port `M`. -/
theorem mulf_comm_G4 {f : (Fin n → Bool) → R} {M : Fin n} (h : Indep f M) :
    mulf f * G4 M = G4 M * mulf f := by
  simp only [G4, mul_sub, sub_mul, mulf_raise h, mulf_lower h]

/-- S14: multiplication by `f` commutes with `D vp vm` when `f` does not depend on any port
where the amplitude is nonzero. -/
theorem mulf_comm_D {f : (Fin n → Bool) → R} {vp vm : Fin n → R}
    (h : ∀ A, (vp A ≠ 0 ∨ vm A ≠ 0) → Indep f A) :
    mulf f * D vp vm = D vp vm * mulf f := by
  unfold D
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : vp A = 0 ∧ vm A = 0
  · simp [term, hA.1, hA.2]
  · have hi : Indep f A := h A (by tauto)
    simp only [term, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mulf_raise hi,
      mulf_lower hi]

lemma G4_sq (M : Fin n) : G4 M * G4 M = -(1 : Module.End R ((Fin n → Bool) → R)) := by
  have h1 := lower_raise_same (R := R) M
  simp only [G4, mul_sub, sub_mul, raise_mul_self, lower_mul_self]
  rw [← h1]; abel

/-- `D vp vm` anticommutes with `G4 M` when the amplitude vanishes on port `M`. -/
theorem D_anticomm_G4 {vp vm : Fin n → R} {M : Fin n} (hp : vp M = 0) (hm : vm M = 0) :
    D vp vm * G4 M + G4 M * D vp vm = 0 := by
  have hG : G4 M = D (Pi.single M (1 : R) : Fin n → R) (Pi.single M (-1 : R) : Fin n → R) := by
    unfold D G4
    rw [Finset.sum_eq_single M]
    · simp [term, sub_eq_add_neg]
      exact (neg_one_smul R _).symm
    · intro b _ hb; simp [term, hb]
    · simp
  rw [hG, D_anticomm]
  have : ∑ A, (vp A * (Pi.single M (-1 : R) : Fin n → R) A + (Pi.single M (1 : R) : Fin n → R) A * vm A) = 0 := by
    apply Finset.sum_eq_zero
    intro A _
    by_cases hA : A = M
    · subst hA; simp [hp, hm]
    · simp [hA]
  rw [this, zero_smul]

/-- S14: for an amplitude vanishing on port `M` and a function `f` independent of port `M`
and of every port where the amplitude is nonzero,
`(D vp vm + G4 * mulf f)^2 = Q vp vm • 1 - mulf f * mulf f`, state by state. -/
theorem mass_square {f : (Fin n → Bool) → R} {vp vm : Fin n → R} {M : Fin n}
    (hp : vp M = 0) (hm : vm M = 0) (hM : Indep f M)
    (hf : ∀ A, (vp A ≠ 0 ∨ vm A ≠ 0) → Indep f A) :
    (D vp vm + G4 M * mulf f) * (D vp vm + G4 M * mulf f) =
      Q vp vm • (1 : Module.End R ((Fin n → Bool) → R)) - mulf f * mulf f := by
  have c1 := mulf_comm_G4 hM
  have c2 := mulf_comm_D hf
  have a := D_anticomm_G4 hp hm
  have hsq := D_sq (R := R) vp vm
  have g := G4_sq (R := R) M
  have t1 : G4 M * mulf f * D vp vm = G4 M * D vp vm * mulf f := by
    rw [mul_assoc, c2, ← mul_assoc]
  have t2 : G4 M * mulf f * (G4 M * mulf f) = G4 M * G4 M * (mulf f * mulf f) := by
    rw [mul_assoc, ← mul_assoc (mulf f), c1, mul_assoc, ← mul_assoc]
  have e : (D vp vm + G4 M * mulf f) * (D vp vm + G4 M * mulf f) =
      D vp vm * D vp vm + (D vp vm * G4 M + G4 M * D vp vm) * mulf f
        + G4 M * G4 M * (mulf f * mulf f) := by
    rw [add_mul, mul_add, mul_add, t1, t2, add_mul, mul_assoc (D vp vm)]
    abel
  rw [e, a, g, hsq, zero_mul, add_zero]
  rw [sub_eq_add_neg]
  congr 1

/-- The multiplication operator of a constant is that scalar times the identity. -/
lemma mulf_const (c : R) : mulf (fun _ : Fin n → Bool => c) = c • (1 : Module.End R _) := by
  ext g y; simp [mulf]

/-- S14, constant case (the single amplitude of S4):
`(D vp vm + c • G4)^2 = (Q vp vm - c * c) • 1`. -/
theorem mass_square_const {vp vm : Fin n → R} {M : Fin n} (hp : vp M = 0) (hm : vm M = 0)
    (c : R) :
    (D vp vm + c • G4 M) * (D vp vm + c • G4 M) =
      (Q vp vm - c * c) • (1 : Module.End R ((Fin n → Bool) → R)) := by
  have h : c • G4 M = G4 M * mulf (fun _ : Fin n → Bool => c) := by
    rw [mulf_const, mul_smul_comm, mul_one]
  rw [h, mass_square hp hm (f := fun _ : Fin n → Bool => c) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl), mulf_const]
  rw [smul_mul_smul_comm, mul_one]
  exact (sub_smul _ _ _).symm

end PartA

section PartB

/-- S15 (reason): the complement of a sign vector has the opposite electric charge. -/
theorem chargeSix_compl : ∀ x : Signs, chargeSix (SevenPortMatter.compl x) = - chargeSix x := by decide

/-- S15: a sign vector and its complement have the same electric charge exactly when the
charge is zero. -/
theorem compl_charge_iff (x : Signs) : chargeSix (SevenPortMatter.compl x) = chargeSix x ↔ chargeSix x = 0 := by
  rw [chargeSix_compl]; omega

/-- The four neutral vectors with three equal colour signs, in the convention of `ParticleD5`
(a true bit is a minus sign): all plus, all minus, and the two whose neutral weak sign
(index 3) is opposite to the other four. -/
def neutralFour : Finset Signs :=
  {![false, false, false, false, false], ![true, true, true, true, true],
   ![false, false, false, true, false], ![true, true, true, false, true]}

/-- S15: the vectors of electric charge zero whose three colour signs agree are exactly the
four of `neutralFour`. -/
theorem neutral_colour_eq : (Finset.univ.filter fun x : Signs =>
    chargeSix x = 0 ∧ x 0 = x 1 ∧ x 1 = x 2) = neutralFour := by decide

/-- S15: the colour condition is automatic for the vectors of electric charge zero. -/
theorem charge_zero_colour_eq : ∀ x : Signs, chargeSix x = 0 → x 0 = x 1 ∧ x 1 = x 2 := by
  decide

/-- S15: two of the four have equal weak signs and two have different weak signs. -/
theorem neutralFour_weak :
    (neutralFour.filter fun x : Signs => x 3 = x 4).card = 2 ∧
      (neutralFour.filter fun x : Signs => x 3 ≠ x 4).card = 2 := by decide

/-- S15: three times the baryon-minus-lepton reading on the four is `3` or `-3`, and the
complement exchanges the two values (the change is `±6`, that is `±2` in baryon minus
lepton number). -/
theorem neutralFour_flip : ∀ x ∈ neutralFour, SevenPortMatter.compl x ∈ neutralFour ∧
    (baryonLepton x = 3 ∨ baryonLepton x = -3) ∧
    baryonLepton (SevenPortMatter.compl x) = - baryonLepton x ∧ baryonLepton (SevenPortMatter.compl x) - baryonLepton x ≠ 0 ∧
    (baryonLepton (SevenPortMatter.compl x) - baryonLepton x = 6 ∨ baryonLepton (SevenPortMatter.compl x) - baryonLepton x = -6) := by
  decide

/-- S15: a simultaneous flip of all five ports that conserves the electric charge acts only
among the four vectors of `neutralFour`, and changes three times the baryon-minus-lepton
reading by six in absolute value. -/
theorem flip_conserving_charge (x : Signs) (h : chargeSix (SevenPortMatter.compl x) = chargeSix x) :
    x ∈ neutralFour ∧ SevenPortMatter.compl x ∈ neutralFour ∧
      |baryonLepton (SevenPortMatter.compl x) - baryonLepton x| = 6 := by
  have h0 := (compl_charge_iff x).1 h
  have hx : x ∈ neutralFour := by
    rw [← neutral_colour_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h0, charge_zero_colour_eq x h0⟩
  have := neutralFour_flip x hx
  refine ⟨hx, this.1, ?_⟩
  rcases this.2.2.2.2 with h6 | h6 <;> rw [h6] <;> norm_num

end PartB

end MarkovScattering.SevenPortMass
