import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four positive settings certify a single visible pole of a finite positive
return spectrum. The spectral representation of reversible returns is the input
to this algebraic theorem. -/

namespace MarkovScattering.PositiveReturnCertificate

open scoped BigOperators

noncomputable def mode (c s : ℝ) : ℝ := s / (1 - s * c)

noncomputable def readout {ι : Type*} [Fintype ι] (a : ℝ) (w c : ι → ℝ) (s : ℝ) : ℝ :=
  a + ∑ i, w i * mode (c i) s

/-- A linear combination of four readings which vanishes on a single pole at r. -/
noncomputable def probe (r : ℝ) (f : ℝ → ℝ) : ℝ :=
  8 * (2 - r)^2 * (f (1/2) - f (1/4))
    - 2 * (4 - 3*r)^2 * (f (3/4) - f (1/4))
    + (32/3) * (1 - r)^2 * (f 1 - f (1/4))

private theorem probe_add (r : ℝ) (f g : ℝ → ℝ) :
    probe r (fun s => f s + g s) = probe r f + probe r g := by unfold probe; ring

private theorem probe_mul (r u : ℝ) (f : ℝ → ℝ) :
    probe r (fun s => u * f s) = u * probe r f := by unfold probe; ring

private theorem probe_const (r a : ℝ) : probe r (fun _ => a) = 0 := by simp [probe]

private theorem probe_sum {ι : Type*} (r : ℝ) (t : Finset ι) (f : ι → ℝ → ℝ) :
    probe r (fun s => ∑ i ∈ t, f i s) = ∑ i ∈ t, probe r (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [probe_const]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, probe_add, ih]

private theorem probe_readout {ι : Type*} [Fintype ι] (r a : ℝ) (w c : ι → ℝ) :
    probe r (readout a w c) = ∑ i, w i * probe r (mode (c i)) := by
  unfold readout
  rw [probe_add, probe_const, zero_add, probe_sum]
  simp only [probe_mul]

theorem probe_mode (r c : ℝ) (hc : c < 1) :
    probe r (mode c) =
      (c-r)^2 / ((1-(1/4)*c) * (1-(1/2)*c) * (1-(3/4)*c) * (1-c)) := by
  have h1 : 1 - (1/4 : ℝ)*c ≠ 0 := by linarith
  have h2 : 1 - (1/2 : ℝ)*c ≠ 0 := by linarith
  have h3 : 1 - (3/4 : ℝ)*c ≠ 0 := by linarith
  have h4 : 1 - c ≠ 0 := by linarith
  unfold probe mode
  simp only [one_mul]
  generalize hq1 : (1 - (1/4 : ℝ)*c) = q1 at *
  generalize hq2 : (1 - (1/2 : ℝ)*c) = q2 at *
  generalize hq3 : (1 - (3/4 : ℝ)*c) = q3 at *
  generalize hq4 : (1 - c) = q4 at *
  field_simp [h1, h2, h3, h4]
  subst q1
  subst q2
  subst q3
  subst q4
  ring

private theorem probe_nonneg (r c : ℝ) (hc : c < 1) : 0 ≤ probe r (mode c) := by
  have h1 : 0 < 1 - (1/4 : ℝ)*c := by linarith
  have h2 : 0 < 1 - (1/2 : ℝ)*c := by linarith
  have h3 : 0 < 1 - (3/4 : ℝ)*c := by linarith
  have h4 : 0 < 1 - c := by linarith
  rw [probe_mode r c hc]
  positivity

/-- The four measured values give a sum of positive terms, each vanishing
exactly at the candidate visible pole. -/
theorem supported_at_of_probe_zero {ι : Type*} [Fintype ι]
    (r a : ℝ) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, c i < 1)
    (hz : probe r (readout a w c) = 0) :
    ∀ i, 0 < w i → c i = r := by
  rw [probe_readout] at hz
  intro i hi
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j) (probe_nonneg r (c j) (hc j)))).1 hz i (Finset.mem_univ i)
  have hp := (mul_eq_zero.mp ht).resolve_left (ne_of_gt hi)
  rw [probe_mode r (c i) (hc i)] at hp
  have h1 : 0 < 1 - (1/4 : ℝ) * c i := by linarith [hc i]
  have h2 : 0 < 1 - (1/2 : ℝ) * c i := by linarith [hc i]
  have h3 : 0 < 1 - (3/4 : ℝ) * c i := by linarith [hc i]
  have h4 : 0 < 1 - c i := by linarith [hc i]
  have hn : (c i - r)^2 = 0 :=
    (div_eq_zero_iff.mp hp).resolve_right (ne_of_gt (mul_pos (mul_pos (mul_pos h1 h2) h3) h4))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hn)

theorem same_all_readings_of_four {ι : Type*} [Fintype ι]
    (r a b d : ℝ) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, c i < 1) (hr : r < 1)
    (h1 : readout a w c (1/4) = b + d * mode r (1/4))
    (h2 : readout a w c (1/2) = b + d * mode r (1/2))
    (h3 : readout a w c (3/4) = b + d * mode r (3/4))
    (h4 : readout a w c 1 = b + d * mode r 1) :
    ∀ s : ℝ, readout a w c s = b + d * mode r s := by
  have hz : probe r (readout a w c) = 0 := by
    calc
      _ = probe r (fun s => b + d * mode r s) := by unfold probe; rw [h1, h2, h3, h4]
      _ = 0 := by rw [probe_add, probe_const, probe_mul, probe_mode r r hr]; simp
  have hsupport := supported_at_of_probe_zero r a w c hw hc hz
  have collapse (s : ℝ) : readout a w c s = a + (∑ i, w i) * mode r s := by
    unfold readout
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : w i = 0
    · simp [h]
    · rw [hsupport i (lt_of_le_of_ne (hw i) (Ne.symm h))]
  have hgap : mode r (1/4) ≠ mode r (1/2) := by
    intro eq
    unfold mode at eq
    have ha : 1 - (1/4 : ℝ)*r ≠ 0 := by linarith
    have hb : 1 - (1/2 : ℝ)*r ≠ 0 := by linarith
    have cross := (div_eq_div_iff ha hb).mp eq
    linarith
  rw [collapse] at h1 h2
  have hprod : ((∑ i, w i) - d) * (mode r (1/4) - mode r (1/2)) = 0 := by linarith only [h1, h2]
  have hweight : (∑ i, w i) = d := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hgap))
  rw [hweight] at h1
  have hoff : a = b := by linarith only [h1]
  intro s
  rw [collapse, hweight, hoff]

end MarkovScattering.PositiveReturnCertificate
