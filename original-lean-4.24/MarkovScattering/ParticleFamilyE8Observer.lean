import MarkovScattering.ParticleFamilyE8Readout
import MarkovScattering.ParticleFamilyObservation
import Mathlib.Tactic.Linarith

/-! An observer criterion on the E8 root-state model. All finite histories
of matter-only readings agree across the three family copies. A calibrated
one-step family window resolves them unless the rates have a precise alias.

The ambient 240 are root states. The eight neutral Cartan directions of the
248-dimensional adjoint representation are not additional root states here.
These model labels are projections onto A2 weights. Assigning them to measured
physical generations requires a separate identification. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

/-- All matter-only finite histories, including the six-class sensor, coincide
between initial states with the same matter coordinates. -/
theorem e8_matter_history [DecidableEq S] (hand : Bool) (ratesD : Fin 5 → ℝ)
    (posD : ∀ i, 0 < ratesD i) (ratesA : Fin 3 → ℝ) (posA : ∀ i, 0 < ratesA i)
    (sensor : Fin 27 → S) (word : List S) (x : Fin 27) (u v : Fin 3) :
    historyProbability (d5A2Walk hand ratesD posD ratesA posA) (sensor ∘ Prod.fst) word (x,u) =
      historyProbability (d5A2Walk hand ratesD posD ratesA posA) (sensor ∘ Prod.fst) word (x,v) :=
  matter_history_independent _ _ sensor word x u v

/-- The unused label of a pair of distinct family weights. -/
def thirdFamily (u v : Fin 3) : Fin 3 := Fin.ofNat 3 (3-u.val-v.val)

/-- The A2 reflection fixing a specified family label. -/
def fixedGenerator (hand : Bool) (v : Fin 3) : Fin 3 :=
  (if hand then ![1,0,2] else ![2,0,1]) v

/-- Rates indexed by the fixed family, rather than by a chosen simple root. -/
def fixedRate (hand : Bool) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  r ∘ fixedGenerator hand

private theorem unique_for_target : ∀ (b : Bool) (u v i : Fin 3),
    a2Action b i u = v ↔ i = fixedGenerator b (if u=v then u else thirdFamily u v) := by
  decide

private theorem family_sum (b : Bool) (r : Fin 3 → ℝ) (u v : Fin 3) :
    ∑ i, r i * (if a2Action b i u = v then 1 else 0) =
      if u = v then fixedRate b r u else fixedRate b r (thirdFamily u v) := by
  simp_rw [unique_for_target]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split <;> rfl

/-- One-step probability of a binary detector for one target family, summing
over the outgoing matter coordinate. -/
noncomputable def familyProbe (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x : Fin 27) (u target : Fin 3) : ℝ :=
  ∑ z, (d5A2Walk hand rD pD rA pA).kernel (x,u) z * (if z.2 = target then 1 else 0)

def familyNumerator (M : ℝ) (β : Fin 3 → ℝ) (u v : Fin 3) : ℝ :=
  if u = v then M + β u else β (thirdFamily u v)

/-- Family probes need no matter readout. Their exact likelihoods depend only
on the total matter rate and the three family rates. -/
theorem familyProbe_formula (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x : Fin 27) (u target : Fin 3) :
    familyProbe hand rD pD rA pA x u target =
      familyNumerator (∑ i, rD i) (fixedRate hand rA) u target /
        ((∑ i, rD i) + ∑ j, rA j) := by
  unfold familyProbe d5A2Walk
  rw [product_expect_right (g := fun y => if y = target then 1 else 0)]
  change ((∑ i, rD i) * (if u = target then 1 else 0) +
    ∑ j, rA j * (if a2Action hand j u = target then 1 else 0)) / _ = _
  rw [family_sum]
  by_cases h : u = target <;> simp [familyNumerator, h, d5Walk, a2Walk]

private theorem third_comm : ∀ u v : Fin 3, thirdFamily u v = thirdFamily v u := by decide

private theorem third_other : ∀ u v z : Fin 3,
    u ≠ v → z ≠ u → z ≠ v → thirdFamily u z = v ∧ thirdFamily v z = u := by decide

private theorem numerator_alias (M : ℝ) (β : Fin 3 → ℝ) (u v : Fin 3) (huv : u ≠ v) :
    (∀ z, familyNumerator M β u z = familyNumerator M β v z) ↔
      β u = β v ∧ β (thirdFamily u v) = M+β u := by
  constructor
  · intro h
    have hu := h u
    have hv := h v
    simp [familyNumerator, huv, Ne.symm huv, third_comm v u] at hu hv
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨he,hb⟩ z
    by_cases hzu : z=u
    · subst z
      simp [familyNumerator, Ne.symm huv, third_comm v u, hb]
    by_cases hzv : z=v
    · subst z
      simp [familyNumerator, huv, hb, he]
    obtain ⟨h₁,h₂⟩ := third_other u v z huv hzu hzv
    simp [familyNumerator, Ne.symm hzu, Ne.symm hzv, h₁, h₂, he]

/-- Exact alias criterion for the one-step family survey. If two starts
differ, their three detector probabilities coincide precisely when the
two fixed-family rates agree and the remaining rate exceeds these by the
total matter rate. -/
theorem familyProbe_alias_iff (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x : Fin 27) (u v : Fin 3) (huv : u ≠ v) :
    (∀ z, familyProbe hand rD pD rA pA x u z = familyProbe hand rD pD rA pA x v z) ↔
      fixedRate hand rA u = fixedRate hand rA v ∧
      fixedRate hand rA (thirdFamily u v) = (∑ i, rD i) + fixedRate hand rA u := by
  have hd : (∑ i, rD i) + ∑ j, rA j ≠ 0 :=
    (add_pos (Finset.sum_pos (fun i _ => pD i) Finset.univ_nonempty)
      (Finset.sum_pos (fun j _ => pA j) Finset.univ_nonempty)).ne'
  simp only [familyProbe_formula, div_left_inj' hd]
  exact numerator_alias _ _ u v huv

/-- Equal family rates give distinct one-step family records, provided the
matter updates have positive total rate. The matter-only record still agrees. -/
theorem equal_rate_family_separates (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (r : ℝ) (hr : 0 < r) (x : Fin 27) (u v : Fin 3) (huv : u ≠ v) :
    ∃ z, familyProbe hand rD pD (fun _ => r) (fun _ => hr) x u z ≠
      familyProbe hand rD pD (fun _ => r) (fun _ => hr) x v z := by
  by_contra! h
  have he := (familyProbe_alias_iff hand rD pD (fun _ => r) (fun _ => hr) x u v huv).1 h
  have hp : 0 < ∑ i, rD i := Finset.sum_pos (fun i _ => pD i) Finset.univ_nonempty
  simp only [fixedRate, Function.comp_apply] at he
  linarith [he.2]

end MarkovScattering.ParticleFamily.E8
