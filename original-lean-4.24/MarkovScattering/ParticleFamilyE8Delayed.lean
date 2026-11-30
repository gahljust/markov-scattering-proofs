import MarkovScattering.ParticleFamilyE8Observer

/-! Delayed family-only records. A one-step row alias cannot be removed by
keeping the full family record at any number of later observation times. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators

/-- Probability of the specified family record starting just after the first
jump. Time zero is deliberately unobserved. -/
noncomputable def delayedFamilyHistory (b : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (word : List (Fin 3)) (x : Fin 27) (u : Fin 3) : ℝ :=
  let W := d5A2Walk b rD pD rA pA
  ∑ z, W.kernel (x,u) z * historyProbability W Prod.snd word z

private theorem family_expect_of_probe (b : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (g : Fin 3 → ℝ) (x : Fin 27) (u : Fin 3) :
    ∑ z, (d5A2Walk b rD pD rA pA).kernel (x,u) z * g z.2 =
      ∑ v, familyProbe b rD pD rA pA x u v * g v := by
  unfold familyProbe
  simp_rw [Finset.sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem delayed_family_factorizes (b : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (word : List (Fin 3)) (x : Fin 27) (u : Fin 3) :
    delayedFamilyHistory b rD pD rA pA word x u =
      ∑ v, familyProbe b rD pD rA pA x u v *
        historyProbability (d5A2Walk b rD pD rA pA) Prod.snd word (0,v) := by
  let W := d5A2Walk b rD pD rA pA
  let g := fun v : Fin 3 => historyProbability W Prod.snd word (0,v)
  calc
    _ = ∑ z, W.kernel (x,u) z * g z.2 := by
      unfold delayedFamilyHistory
      apply Finset.sum_congr rfl
      intro z _
      have h := family_history_independent (d5Walk b rD pD) (a2Walk b rA pA) id
        word z.1 0 z.2
      exact congrArg (_ * ·) h
    _ = _ := family_expect_of_probe b rD pD rA pA g x u

private theorem delayed_single (b : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x : Fin 27) (u v : Fin 3) :
    delayedFamilyHistory b rD pD rA pA [v] x u = familyProbe b rD pD rA pA x u v := by
  simp only [delayedFamilyHistory, familyProbe, historyProbability, mul_one,
    ParticleWalk.Walk.kernel_row_sum]

/-- Retaining any finite sequence of delayed family labels distinguishes
exactly the pairs already distinguishable by the one-step survey. -/
theorem delayed_family_alias_iff (b : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x : Fin 27) (u v : Fin 3) (huv : u ≠ v) :
    (∀ word, delayedFamilyHistory b rD pD rA pA word x u =
      delayedFamilyHistory b rD pD rA pA word x v) ↔
      fixedRate b rA u = fixedRate b rA v ∧
      fixedRate b rA (thirdFamily u v) = (∑ i, rD i) + fixedRate b rA u := by
  rw [← familyProbe_alias_iff b rD pD rA pA x u v huv]
  constructor
  · intro h z
    simpa only [delayed_single] using h [z]
  · intro h word
    rw [delayed_family_factorizes, delayed_family_factorizes]
    simp only [h]


/-- Concrete positive rates for which two distinct families are forever
aliased in the delayed family-only survey. -/
def aliasRates (hand : Bool) (i : Fin 3) : ℝ :=
  if i = fixedGenerator hand 2 then 6 else 1

theorem aliasRates_pos (hand : Bool) (i : Fin 3) : 0 < aliasRates hand i := by
  unfold aliasRates
  split <;> norm_num

theorem positive_rate_alias_example (hand : Bool) (x : Fin 27) (word : List (Fin 3)) :
    delayedFamilyHistory hand (fun _ => 1) (fun _ => zero_lt_one)
      (aliasRates hand) (aliasRates_pos hand) word x 0 =
    delayedFamilyHistory hand (fun _ => 1) (fun _ => zero_lt_one)
      (aliasRates hand) (aliasRates_pos hand) word x 1 := by
  apply (delayed_family_alias_iff hand (fun _ => 1) (fun _ => zero_lt_one)
    (aliasRates hand) (aliasRates_pos hand) x 0 1 (by decide)).2 _ word
  have h0 : ∀ b, fixedGenerator b 0 ≠ fixedGenerator b 2 := by decide
  have h1 : ∀ b, fixedGenerator b 1 ≠ fixedGenerator b 2 := by decide
  have ht : thirdFamily 0 1 = 2 := by decide
  norm_num [fixedRate, aliasRates, h0 hand, h1 hand, ht]

/-- The positive matter update rate supplies the nonzero signal contrast at
equal family rates, using the window selecting the first initial label. -/
theorem equal_rates_contrast (hand : Bool) (rD : Fin 5 → ℝ) (pD : ∀ i, 0 < rD i)
    (r : ℝ) (hr : 0 < r) (x : Fin 27) (u v : Fin 3) (huv : u ≠ v) :
    familyProbe hand rD pD (fun _ => r) (fun _ => hr) x u u -
      familyProbe hand rD pD (fun _ => r) (fun _ => hr) x v u =
        (∑ i, rD i) / ((∑ i, rD i) + 3*r) := by
  simp only [familyProbe_formula, familyNumerator, if_true, if_neg huv.symm,
    fixedRate, Function.comp_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← sub_div, add_sub_cancel_right]

end MarkovScattering.ParticleFamily.E8
