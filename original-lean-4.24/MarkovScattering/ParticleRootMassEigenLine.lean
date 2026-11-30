import MarkovScattering.ParticleRootMassWeak
import MarkovScattering.ParticleRootMassLine

namespace MarkovScattering.ParticleRootMass.EigenLine

open ParticleDiracLine
open scoped Matrix

noncomputable section

abbrev Orbital := Fin 4
abbrev Family := Fin 3
abbrev Site := Orbital × Family
abbrev Full := Matrix Site Site ℂ
abbrev Embedding := Matrix Site Orbital ℂ

/-- The last two spatial orbitals use the doublet family frame. -/
def doublet (o : Orbital) : Bool := decide (2 ≤ o.val)

def wave (L R : Family → ℂ) (o : Orbital) : Family → ℂ :=
  if doublet o then L else R

def embed (L R : Family → ℂ) : Embedding :=
  fun a o => if a.1 = o then wave L R o a.2 else 0

def familyBlind (A : SpinMatrix) : Full :=
  fun a b => if a.2 = b.2 then A a.1 b.1 else 0

/-- Rows in the doublet read the forward mass block. Singlet rows read its adjoint. -/
def restBlock (M : Mix) : Full :=
  fun a b => weylBeta a.1 b.1 * (if doublet a.1 then M else Mᴴ) a.2 b.2

def hamiltonian (p : Momentum) (M : Mix) : Full :=
  familyBlind (weylSpatial p) + restBlock M

def minimalInsertion (q : ℝ) (ε₀ : ℂ) (ε : Fin 3 → ℂ) : SpinMatrix :=
  ((q : ℂ) * ε₀) • (1 : SpinMatrix) + ParticlePhoton.continuumSpatialInsertion q ε

def PreservesHand (A : SpinMatrix) : Prop :=
  ∀ i j, doublet i ≠ doublet j → A i j = 0

theorem familyBlind_intertwines (A : SpinMatrix) (hA : PreservesHand A)
    (L R : Family → ℂ) :
    familyBlind A * embed L R = embed L R * A := by
  ext ⟨o,f⟩ j
  simp only [Matrix.mul_apply, familyBlind, embed, Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, mul_ite]
  by_cases h : doublet o = doublet j
  · rw [show wave L R o f = wave L R j f by simp [wave, h], mul_comm]
  · rw [hA o j h, zero_mul, mul_zero]

theorem spatial_preservesHand (p : Momentum) : PreservesHand (weylSpatial p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [doublet, weylSpatial] at *

private theorem beta_flipsHand (i j : Orbital) (h : doublet i = doublet j) :
    weylBeta i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [doublet, weylBeta] at *

theorem insertion_preservesHand (q : ℝ) (ε₀ : ℂ) (ε : Fin 3 → ℂ) :
    PreservesHand (minimalInsertion q ε₀ ε) := by
  intro i j h
  have hij : i ≠ j := fun e => h (congrArg doublet e)
  simp only [minimalInsertion, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
    smul_zero, zero_add, ParticlePhoton.continuumSpatialInsertion]
  have ha (k : Fin 3) : ParticlePhoton.weylAlpha k i j = 0 := by
    exact spatial_preservesHand _ i j h
  simp [ha]

theorem rest_intertwines (M : Mix) (L R : Family → ℂ) (m : ℂ)
    (hl : M *ᵥ R = m • L) (hr : Mᴴ *ᵥ L = m • R) :
    restBlock M * embed L R = embed L R * (m • weylBeta) := by
  ext ⟨o,f⟩ j
  simp only [Matrix.mul_apply, embed, restBlock, Fintype.sum_prod_type, Matrix.smul_apply]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, mul_ite,
    mul_assoc, ← Finset.mul_sum]
  by_cases h : doublet o = doublet j
  · rw [beta_flipsHand o j h]
    simp
  · cases ho : doublet o <;> cases hj : doublet j
    · exact False.elim (h (ho.trans hj.symm))
    · simp only [wave, ho, hj, Bool.false_eq_true, if_false, if_true]
      rw [show (∑ x, Mᴴ f x * L x) = m * R f from congrFun hr f]
      ring
    · simp only [wave, ho, hj, Bool.false_eq_true, if_false, if_true]
      rw [show (∑ x, M f x * R x) = m * L f from congrFun hl f]
      ring
    · exact False.elim (h (ho.trans hj.symm))

theorem hamiltonian_intertwines (p : Momentum) (M : Mix) (L R : Family → ℂ) (m : ℂ)
    (hl : M *ᵥ R = m • L) (hr : Mᴴ *ᵥ L = m • R) :
    hamiltonian p M * embed L R = embed L R * weylHamiltonian p m := by
  rw [hamiltonian, Matrix.add_mul, familyBlind_intertwines _ (spatial_preservesHand _) _ _,
    rest_intertwines M L R m hl hr, weylHamiltonian, Matrix.mul_add]

theorem insertion_intertwines (q : ℝ) (ε₀ : ℂ) (ε : Fin 3 → ℂ) (L R : Family → ℂ) :
    familyBlind (minimalInsertion q ε₀ ε) * embed L R = embed L R * minimalInsertion q ε₀ ε :=
  familyBlind_intertwines _ (insertion_preservesHand q ε₀ ε) L R

theorem massBlock_singularPair (U V : Mix) (m : Family → ℝ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (i : Family) :
    massBlock U V m *ᵥ (fun j => V j i) = (m i : ℂ) • (fun j => U j i) ∧
    (massBlock U V m)ᴴ *ᵥ (fun j => U j i) = (m i : ℂ) • (fun j => V j i) := by
  have hforward : massBlock U V m * V = U * Matrix.diagonal (fun i => (m i : ℂ)) := by
    rw [massBlock, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hback : (massBlock U V m)ᴴ * U = V * Matrix.diagonal (fun i => (m i : ℂ)) := by
    simp only [massBlock, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
    have hm : star (fun i => (m i : ℂ)) = fun i => (m i : ℂ) := by
      funext j
      exact Complex.conj_ofReal (m j)
    rw [hm]
  constructor <;> funext j
  · have h := congrArg (fun A : Mix => A j i) hforward
    simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, mul_comm] using h
  · have h := congrArg (fun A : Mix => A j i) hback
    simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, mul_comm] using h

/-- Both directions of the arbitrary complex rest block are phase readings of
the same nonnegative destination-budget arrays. -/
theorem common_forward_backward_budget (M : Channel → Mix) :
    ∃ B : ℝ, 0 < B ∧ ∀ c i j,
      (∀ r, 0 ≤ massRates B (M c) i j r ∧ 0 ≤ massRates B (M c)ᴴ i j r) ∧
      (∑ r, massRates B (M c) i j r) = B ∧
      (∑ r, massRates B (M c)ᴴ i j r) = B ∧
      (∑ r, (massRates B (M c) i j r : ℂ) * FourPhase.phase r) = M c i j ∧
      (∑ r, (massRates B (M c)ᴴ i j r : ℂ) * FourPhase.phase r) = (M c)ᴴ i j := by
  obtain ⟨B, hB, hM⟩ := common_budget M
  refine ⟨B, hB, fun c i j => ⟨?_, unmarked_turnRate .., unmarked_turnRate ..,
    mass_from_rates .., mass_from_rates ..⟩⟩
  intro r
  exact ⟨turnRate_nonneg (hM c i j) r,
    turnRate_nonneg (conjugate_budget B (M c) (hM c) i j) r⟩

def kinetic (p : Momentum) (M : Mix) : Full := p 0 • 1 - hamiltonian p M

def modeKinetic (p : Momentum) (m : ℂ) : SpinMatrix := p 0 • 1 - weylHamiltonian p m

theorem kinetic_intertwines (p : Momentum) (M : Mix) (L R : Family → ℂ) (m : ℂ)
    (hl : M *ᵥ R = m • L) (hr : Mᴴ *ᵥ L = m • R) :
    kinetic p M * embed L R = embed L R * modeKinetic p m := by
  simp only [kinetic, modeKinetic, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hamiltonian_intertwines p M L R m hl hr]

theorem mode_right_inverse (p : Momentum) (m : ℂ) (hp : virtuality p m ≠ 0) :
    modeKinetic p m * ((toWeyl * freePropagator p m * fromWeyl) * weylBeta) = 1 := by
  let Q := modeKinetic p m
  let W := toWeyl * freePropagator p m * fromWeyl
  have hw : (weylBeta * Q) * W = 1 := by
    dsimp only [Q, modeKinetic]
    rw [weylKinetic_eq]
    change (toWeyl * freeKinetic p m * fromWeyl) * (toWeyl * freePropagator p m * fromWeyl) = 1
    calc
      _ = toWeyl * (freeKinetic p m * (fromWeyl * toWeyl) * freePropagator p m) * fromWeyl := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [fromWeyl_toWeyl, Matrix.mul_one, (freePropagator_inverse p m hp).1,
        Matrix.mul_one, toWeyl_fromWeyl]
  have hQ : Q * (W * weylBeta) = 1 := by
    calc
      _ = ((weylBeta * weylBeta) * Q) * (W * weylBeta) := by rw [weylBeta_square, Matrix.one_mul]
      _ = weylBeta * ((weylBeta * Q) * W) * weylBeta := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hw, Matrix.mul_one, weylBeta_square]
  exact hQ

/-- Off shell, any full left inverse restricts to the established Weyl/Dirac
propagator after the small Hamiltonian partner swap. -/
theorem leftInverse_intertwines (p : Momentum) (M : Mix) (L R : Family → ℂ) (m : ℂ)
    (hl : M *ᵥ R = m • L) (hr : Mᴴ *ᵥ L = m • R) (hp : virtuality p m ≠ 0)
    (G : Full) (hG : G * kinetic p M = 1) :
    G * embed L R = embed L R *
      ((toWeyl * freePropagator p m * fromWeyl) * weylBeta) := by
  let Q := modeKinetic p m
  let W := toWeyl * freePropagator p m * fromWeyl
  have hQ : Q * (W * weylBeta) = 1 := mode_right_inverse p m hp
  have hK : kinetic p M * embed L R = embed L R * Q :=
    kinetic_intertwines p M L R m hl hr
  calc
    G * embed L R = (G * embed L R) * (Q * (W * weylBeta)) := by rw [hQ, Matrix.mul_one]
    _ = G * (embed L R * Q) * (W * weylBeta) := by simp only [Matrix.mul_assoc]
    _ = (G * kinetic p M) * embed L R * (W * weylBeta) := by
      rw [← hK]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hG, Matrix.one_mul]

theorem resolvent_intertwines (p : Momentum) (M : Mix) (L R : Family → ℂ) (m : ℂ)
    (hl : M *ᵥ R = m • L) (hr : Mᴴ *ᵥ L = m • R) (hp : virtuality p m ≠ 0)
    (hdet : IsUnit (kinetic p M).det) :
    (kinetic p M)⁻¹ * embed L R = embed L R *
      ((toWeyl * freePropagator p m * fromWeyl) * weylBeta) :=
  leftInverse_intertwines p M L R m hl hr hp _ (Matrix.nonsing_inv_mul _ hdet)

/-- Arbitrary ordered insertion/propagation products preserve the same mode. -/
theorem word_intertwines (L R : Family → ℂ) (w : List (Full × SpinMatrix))
    (h : ∀ A ∈ w, A.1 * embed L R = embed L R * A.2) :
    (w.map Prod.fst).prod * embed L R = embed L R * (w.map Prod.snd).prod := by
  induction w with
  | nil => simp
  | cons A tail ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc, ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),
      ← Matrix.mul_assoc, h A (List.mem_cons_self), Matrix.mul_assoc]

/-- Normalized singular columns give an isometric embedding of the four spin orbitals. -/
theorem embedding_pair (U V : Mix) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (i j : Family) :
    (embed (fun f => U f i) (fun f => V f i))ᴴ *
      embed (fun f => U f j) (fun f => V f j) =
        if i = j then 1 else 0 := by
  have hu (a b : Family) : (∑ f, star (U f a) * U f b) = (1 : Mix) a b := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg (fun T : Mix => T a b) hU
  have hv (a b : Family) : (∑ f, star (V f a) * V f b) = (1 : Mix) a b := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg (fun T : Mix => T a b) hV
  ext o k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embed, Fintype.sum_prod_type,
    mul_ite, mul_zero]
  by_cases h : o = k
  · subst k
    cases ho : doublet o
    · simp [wave, ho, apply_ite (fun M : SpinMatrix => M o o)]
      exact hv i j
    · simp [wave, ho, apply_ite (fun M : SpinMatrix => M o o)]
      exact hu i j
  · simp [Ne.symm h, h, apply_ite (fun M : SpinMatrix => M o k)]

theorem embeddings_complete (U V : Mix) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    let E := fun i => embed (fun f => U f i) (fun f => V f i)
    (∑ i, E i * (E i)ᴴ) = (1 : Full) := by
  dsimp only
  have hu (a b : Family) : (∑ i, U a i * star (U b i)) = (1 : Mix) a b := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun T : Mix => T a b) (Matrix.mul_eq_one_comm.mp hU)
  have hv (a b : Family) : (∑ i, V a i * star (V b i)) = (1 : Mix) a b := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun T : Mix => T a b) (Matrix.mul_eq_one_comm.mp hV)
  ext ⟨o,f⟩ ⟨k,g⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, embed,
    ite_mul, zero_mul]
  by_cases h : o = k
  · subst k
    cases ho : doublet o
    · simp [wave, ho, Matrix.one_apply]
      exact hv f g
    · simp [wave, ho, Matrix.one_apply]
      exact hu f g
  · simp [Ne.symm h, h]

private theorem det_unit_of_right_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (K R : Matrix n n ℂ) (hR : K * R = 1) : IsUnit K.det := by
  apply isUnit_of_mul_eq_one _ R.det
  rw [← Matrix.det_mul, hR, Matrix.det_one]

theorem full_right_inverse_of_all_offshell (U V : Mix) (m : Family → ℝ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (p : Momentum)
    (hoff : ∀ i, virtuality p (m i : ℂ) ≠ 0) :
    ∃ R : Full, kinetic p (massBlock U V m) * R = 1 := by
  let E := fun i => embed (fun f => U f i) (fun f => V f i)
  let K := kinetic p (massBlock U V m)
  let G := fun i => (toWeyl * freePropagator p (m i : ℂ) * fromWeyl) * weylBeta
  let R : Full := ∑ i, E i * G i * (E i)ᴴ
  have hR : K * R = 1 := by
    dsimp only [R]
    rw [Matrix.mul_sum, ← embeddings_complete U V hU hV]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hl, hr⟩ := massBlock_singularPair U V m hU hV i
    have hK : K * E i = E i * modeKinetic p (m i : ℂ) :=
      kinetic_intertwines p _ _ _ _ hl hr
    calc
      _ = (K * E i) * G i * (E i)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (E i * (modeKinetic p (m i : ℂ) * G i)) * (E i)ᴴ := by
        rw [hK]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [mode_right_inverse p _ (hoff i), Matrix.mul_one]
  exact ⟨R, hR⟩

theorem full_invertible_of_all_offshell (U V : Mix) (m : Family → ℝ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (p : Momentum)
    (hoff : ∀ i, virtuality p (m i : ℂ) ≠ 0) :
    IsUnit (kinetic p (massBlock U V m)).det := by
  obtain ⟨R, hR⟩ := full_right_inverse_of_all_offshell U V m hU hV p hoff
  exact det_unit_of_right_inverse _ R hR

/-- This is the same covariant insertion as in the existing Dirac-line model. -/
theorem insertion_covariant (q : ℝ) (ε : Momentum) :
    weylBeta * minimalInsertion q (ε 0) (fun j => ε j.succ) =
      (q : ℂ) • weylSlash ε := by
  rw [minimalInsertion, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    ParticlePhoton.continuumSpatialInsertion_covariant]
  change ((q : ℂ) * ε 0) • weylBeta + (q : ℂ) • weylSlash ![0, ε 1, ε 2, ε 3] = _
  have h₂ : (![0, ε 1, ε 2, ε 3] : Momentum) 2 = ε 2 := rfl
  have h₃ : (![0, ε 1, ε 2, ε 3] : Momentum) 3 = ε 3 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [h₂, h₃, weylBeta, weylSlash, Matrix.smul_apply, mul_add, mul_sub, sub_eq_add_neg]

/-- The factors in an ordered tree line are either a photon insertion or a
free segment. The charge and external polarisations are experimental settings. -/
def fullFactor (M : Mix) (q : ℝ) : Momentum ⊕ Momentum → Full
  | .inl ε => familyBlind (minimalInsertion q (ε 0) (fun j => ε j.succ))
  | .inr p => (kinetic p M)⁻¹

def modeFactor (m : ℂ) (q : ℝ) : Momentum ⊕ Momentum → SpinMatrix
  | .inl ε => minimalInsertion q (ε 0) (fun j => ε j.succ)
  | .inr p => (toWeyl * freePropagator p m * fromWeyl) * weylBeta

/-- Compress the physical line word to any one of the arbitrary complex
mass-block's singular pairs. Distinct family measurements vanish. -/
theorem compressed_line (U V : Mix) (m : Family → ℝ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (i j : Family) (q : ℝ)
    (w : List (Momentum ⊕ Momentum))
    (hoff : ∀ p, Sum.inr p ∈ w → virtuality p (m j : ℂ) ≠ 0)
    (hfull : ∀ p, Sum.inr p ∈ w → IsUnit (kinetic p (massBlock U V m)).det) :
    let E := fun k => embed (fun f => U f k) (fun f => V f k)
    (E i)ᴴ * ((w.map (fullFactor (massBlock U V m) q)).prod * E j) =
      if i = j then (w.map (modeFactor (m j) q)).prod else 0 := by
  dsimp only
  let E := fun (k : Family) => embed (fun f => U f k) (fun f => V f k)
  let full := fullFactor (massBlock U V m) q
  let small := modeFactor (m j) q
  have local_step : ∀ a ∈ w, full a * E j = E j * small a := by
    intro a ha
    cases a with
    | inl ε => exact insertion_intertwines q (ε 0) (fun j => ε j.succ) _ _
    | inr p =>
      obtain ⟨hl, hr⟩ := massBlock_singularPair U V m hU hV j
      exact resolvent_intertwines p _ _ _ (m j) hl hr (hoff p ha) (hfull p ha)
  have h := word_intertwines (fun f => U f j) (fun f => V f j)
    (w.map (fun a => (full a, small a))) (fun a ha => by
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact local_step a' ha')
  have hword : (w.map full).prod * E j = E j * (w.map small).prod := by
    simpa only [List.map_map] using h
  change (E i)ᴴ * ((w.map full).prod * E j) = _
  rw [hword, ← Matrix.mul_assoc, embedding_pair U V hU hV]
  split <;> simp [small]

/-- Once every family pole is avoided, the actual full inverse exists at
each segment and the compressed line uses only the selected family mass. -/
theorem compressed_line_offshell (U V : Mix) (m : Family → ℝ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (i j : Family) (q : ℝ)
    (w : List (Momentum ⊕ Momentum))
    (hoff : ∀ p, Sum.inr p ∈ w → ∀ k, virtuality p (m k : ℂ) ≠ 0) :
    let E := fun k => embed (fun f => U f k) (fun f => V f k)
    (E i)ᴴ * ((w.map (fullFactor (massBlock U V m) q)).prod * E j) =
      if i = j then (w.map (modeFactor (m j) q)).prod else 0 :=
  compressed_line U V m hU hV i j q w (fun p hp => hoff p hp j)
    (fun p hp => full_invertible_of_all_offshell U V m hU hV p (hoff p hp))

/-- Exactly the four family frames used for the simultaneously measured
quark and lepton currents also support the charged Dirac-line restriction. -/
theorem measured_matter_line (Q L : Mix) (hq : Qᴴ * Q = 1) (hl : Lᴴ * L = 1)
    (m : Channel → Family → ℝ) (c : Channel) (i j : Family) (q : ℝ)
    (w : List (Momentum ⊕ Momentum))
    (hoff : ∀ p, Sum.inr p ∈ w → ∀ k, virtuality p (m c k : ℂ) ≠ 0) :
    let U := leftFrame Q L c
    let M := massBlock U 1 (m c)
    let E := fun k => embed (fun f => U f k) (fun f => (1 : Mix) f k)
    (E i)ᴴ * ((w.map (fullFactor M q)).prod * E j) =
      if i = j then (w.map (modeFactor (m c j) q)).prod else 0 := by
  have hu : (leftFrame Q L c)ᴴ * leftFrame Q L c = 1 := by
    cases c <;> simp [leftFrame, hq, hl]
  exact compressed_line_offshell (leftFrame Q L c) 1 (m c) hu (by simp) i j q w hoff

/-- In a neighboring free-segment and photon pair, the partner swap cancels
between them and the two factors are the standard covariant factors. -/
theorem mode_pair_covariant (m : ℂ) (q : ℝ) (p ε : Momentum) :
    modeFactor m q (.inr p) * modeFactor m q (.inl ε) =
      toWeyl * (freePropagator p m * (q : ℂ) • slash ε) * fromWeyl := by
  change ((toWeyl * freePropagator p m * fromWeyl) * weylBeta) *
    minimalInsertion q (ε 0) (fun j => ε j.succ) = _
  rw [Matrix.mul_assoc, insertion_covariant, weylSlash_eq]
  calc
    _ = (q : ℂ) • (toWeyl * (freePropagator p m * (fromWeyl * toWeyl) * slash ε) *
      fromWeyl) := by simp only [Matrix.mul_assoc, Matrix.mul_smul]
    _ = _ := by simp only [fromWeyl_toWeyl, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]

end
end MarkovScattering.ParticleRootMass.EigenLine
