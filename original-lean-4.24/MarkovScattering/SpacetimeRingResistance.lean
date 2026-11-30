import MarkovScattering.SpacetimeCycleTrace
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Int.Interval

/-!
# Lifted ring conductances and harmonic exits

On the integer lift, the ratio of adjacent positive conductances specifies the
bias at a site. A harmonic function has constant conductance times slope.
The effective resistance of a segment is therefore the sum of its edge
resistances. Multiplying edge odds across one period telescopes exactly.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators

def ringForward (c : ℤ → ℝ) (t : ℤ) : ℝ := c t / (c t + c (t - 1))

def ringBackward (c : ℤ → ℝ) (t : ℤ) : ℝ := c (t - 1) / (c t + c (t - 1))

theorem ringForward_add_backward {c : ℤ → ℝ} (hc : ∀ t, 0 < c t) (t : ℤ) :
    ringForward c t + ringBackward c t = 1 := by
  unfold ringForward ringBackward
  rw [← add_div, div_self (add_pos (hc t) (hc (t - 1))).ne']

/-- Sum of edge resistances on the directed segment from a to b. -/
def ringResistance (c : ℤ → ℝ) (a b : ℤ) : ℝ :=
  ∑ j ∈ Finset.Ico a b, (c j)⁻¹

theorem ringResistance_self (c : ℤ → ℝ) (a : ℤ) : ringResistance c a a = 0 := by
  simp [ringResistance]

theorem ringResistance_succ {c : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b) :
    ringResistance c a (b + 1) = ringResistance c a b + (c b)⁻¹ := by
  unfold ringResistance
  have hset : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

theorem ringResistance_edge (c : ℤ → ℝ) (a : ℤ) :
    ringResistance c a (a + 1) = (c a)⁻¹ := by
  rw [ringResistance_succ le_rfl, ringResistance_self, zero_add]

theorem ringResistance_pos {c : ℤ → ℝ} (hc : ∀ t, 0 < c t) {a b : ℤ} (hab : a < b) :
    0 < ringResistance c a b := by
  unfold ringResistance
  exact Finset.sum_pos (fun j _ => inv_pos.mpr (hc j))
    ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩

theorem ringResistance_nonneg {c : ℤ → ℝ} (hc : ∀ t, 0 < c t) (a b : ℤ) :
    0 ≤ ringResistance c a b := by
  unfold ringResistance
  exact Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hc j).le

theorem ringResistance_add (c : ℤ → ℝ) {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    ringResistance c a d = ringResistance c a b + ringResistance c b d := by
  unfold ringResistance
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbd,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b d)]

theorem ringResistance_shift {c : ℤ → ℝ} {N : ℤ} {H : ℝ}
    (hperiod : ∀ t, c (t + N) = H * c t) (a b : ℤ) :
    ringResistance c (a + N) (b + N) = H⁻¹ * ringResistance c a b := by
  unfold ringResistance
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun j _ => j + N)
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · intro j hj k hk he
    omega
  · intro j hj
    refine ⟨j - N, ?_, by omega⟩
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · intro j hj
    rw [hperiod, mul_inv]

/-- Harmonicity as an equality of conductance times slope on consecutive edges. -/
def RingHarmonic (c : ℤ → ℝ) (a b : ℤ) (g : ℤ → ℝ) : Prop :=
  ∀ t, a < t → t < b →
    c t * (g (t + 1) - g t) = c (t - 1) * (g t - g (t - 1))

theorem ringHarmonic_of_first_step {c : ℤ → ℝ} (hc : ∀ t, 0 < c t)
    {a b : ℤ} {g : ℤ → ℝ}
    (hg : ∀ t, a < t → t < b →
      g t = ringForward c t * g (t + 1) + ringBackward c t * g (t - 1)) :
    RingHarmonic c a b g := by
  intro t hleft hright
  have h := hg t hleft hright
  unfold ringForward ringBackward at h
  field_simp [(add_pos (hc t) (hc (t - 1))).ne'] at h
  linarith only [h]

/-- The normalized series resistance is the unique first-hit interpolation
on a nearest-neighbor segment. -/
theorem ringHarmonic_eq {c : ℤ → ℝ} (hc : ∀ t, 0 < c t)
    {a b t : ℤ} (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) {g : ℤ → ℝ}
    (hg : RingHarmonic c a b g) :
    g t = g a + (g b - g a) * ringResistance c a t / ringResistance c a b := by
  let K := c a * (g (a + 1) - g a)
  have hslope (j : ℕ) (hj : a + (j : ℤ) < b) :
      c (a + (j : ℤ)) * (g (a + (j : ℤ) + 1) - g (a + (j : ℤ))) = K := by
    induction j with
    | zero => simp [K]
    | succ j ih =>
      rw [hg _ (by omega) hj]
      have hj' : a + (j : ℤ) < b := by omega
      rw [show a + ((j + 1 : ℕ) : ℤ) = a + (j : ℤ) + 1 by omega, add_sub_cancel_right]
      exact ih hj'
  have hsum (j : ℕ) (hj : a + (j : ℤ) ≤ b) :
      g (a + (j : ℤ)) = g a + K * ringResistance c a (a + (j : ℤ)) := by
    induction j with
    | zero => simp [ringResistance_self]
    | succ j ih =>
      push_cast at hj ⊢
      rw [show a + ((j : ℤ) + 1) = a + (j : ℤ) + 1 by omega]
      rw [ringResistance_succ (show a ≤ a + (j : ℤ) by omega)]
      have h := hslope j (by omega)
      have hprev := ih (by omega)
      have hdelta : g (a + (j : ℤ) + 1) - g (a + (j : ℤ)) = K * (c (a + (j : ℤ)))⁻¹ := by
        rw [← div_eq_mul_inv, eq_div_iff (hc _).ne', mul_comm]
        exact h
      linarith only [hprev, hdelta, mul_add K (ringResistance c a (a + (j : ℤ))) ((c (a + (j : ℤ)))⁻¹)]
  have hvalue (x : ℤ) (hax : a ≤ x) (hxb : x ≤ b) :
      g x = g a + K * ringResistance c a x := by
    have hx : a + (Int.toNat (x - a) : ℤ) = x := by omega
    simpa only [hx] using hsum (Int.toNat (x - a)) (by omega)
  have hb := hvalue b hab.le le_rfl
  have hK : K = (g b - g a) / ringResistance c a b := by
    rw [eq_div_iff (ringResistance_pos hc hab).ne']
    linarith only [hb]
  nth_rw 1 [hvalue t hat htb]
  rw [hK]
  ring

/-- Telescoping products of positive adjacent ratios. -/
theorem ring_odds_telescopes (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) (m : ℕ) :
    (∏ j ∈ Finset.range m, f (j + 1) / f j) = f m / f 0 := by
  induction m with
  | zero => simp [(hf 0).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [(hf m).ne', (hf 0).ne']

/-- The product of directional odds across a full parent period is its
conductance twist. -/
theorem ring_parent_holonomy {c : ℤ → ℝ} (hc : ∀ t, 0 < c t) (n : ℕ) {H : ℝ}
    (hperiod : ∀ t, c (t + (n : ℤ)) = H * c t) (a : ℤ) :
    (∏ j ∈ Finset.range n, ringForward c (a + (j : ℤ)) /
      ringBackward c (a + (j : ℤ))) = H := by
  let f (j : ℕ) := c (a - 1 + (j : ℤ))
  calc
    _ = ∏ j ∈ Finset.range n, f (j + 1) / f j := by
      apply Finset.prod_congr rfl
      intro j hj
      unfold ringForward ringBackward f
      rw [div_div_div_cancel_right₀ (add_pos (hc _) (hc _)).ne']
      push_cast
      congr 2 <;> omega
    _ = f n / f 0 := ring_odds_telescopes f (fun _ => hc _) n
    _ = H := by
      simp only [f, Nat.cast_zero, add_zero, hperiod, mul_div_cancel_right₀ _ (hc _).ne']

end

end MarkovScattering.Spacetime
