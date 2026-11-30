import MarkovScattering.ParticleRootMassSpin
import MarkovScattering.ParticlePhotonVertex

/-! A positive Wilson mass regulator on the paired, broken-phase charged
orbitals. Its signed family event is an on-site swap and oppositely signed
nearest-neighbour swaps. The latter preserve electric charge. This is a
regulator of the free and electromagnetic model. -/

namespace MarkovScattering.ParticleRootMass

open scoped BigOperators Topology
open Filter
noncomputable section

def wilsonGap (a w m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  m + (w/a)*∑ j, (1-Real.cos (k j))

def latticeEnergySq (a w m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (∑ j, (Real.sin (k j)/a)^2) + (wilsonGap a w m k)^2

private theorem nonneg_cos (x : ℝ) : 0 ≤ 1-Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)

/-- Uniform bound over the entire Brillouin zone, including sequences that
approach but never reach a corner. A bounded-energy sequence must have
1-cos(k_j) → 0 on every axis as a → 0+. -/
theorem bounded_energy_localizes {a w m E : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hm : 0 ≤ m) (hE : 0 ≤ E) (k : Fin 3 → ℝ) (h : latticeEnergySq a w m k ≤ E^2)
    (j : Fin 3) : 1-Real.cos (k j) ≤ a*E/w := by
  have hs := Finset.single_le_sum (f := fun i => 1-Real.cos (k i))
    (fun i _ => nonneg_cos (k i)) (Finset.mem_univ j)
  have hk : 0 ≤ ∑ i, (1-Real.cos (k i)) := Finset.sum_nonneg fun i _ => nonneg_cos _
  have hg : 0 ≤ wilsonGap a w m k := add_nonneg hm (mul_nonneg (div_nonneg hw.le ha.le) hk)
  have he : wilsonGap a w m k ≤ E := by
    have hn : 0 ≤ ∑ i, (Real.sin (k i)/a)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold latticeEnergySq at h
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hs (div_nonneg hw.le ha.le)
  have h₂ : w / a * (1-Real.cos (k j)) ≤ E := by unfold wilsonGap at he; linarith
  rw [le_div_iff₀ hw]
  field_simp [ha.ne'] at h₂
  nlinarith

theorem corner_mass (a w m : ℝ) (s : Fin 3 → Bool) :
    wilsonGap a w m (fun j => if s j then Real.pi else 0) =
      m + (2*w/a)*((Finset.univ.filter (fun j => s j = true)).card : ℝ) := by
  have h (i : Fin 3) : 1 - Real.cos (if s i then Real.pi else 0) =
      if s i then (2 : ℝ) else 0 := by cases s i <;> norm_num
  simp only [wilsonGap, h]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Writing the vanishing Wilson correction in sinc variables gives a
continuous extension to zero spacing. -/
def wilsonFixed (a w m : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  m + a*w/2 * ∑ j, (p j*Real.sinc (a*p j/2))^2

theorem wilson_fixed_formula {a : ℝ} (ha : a ≠ 0) (w m : ℝ) (p : Fin 3 → ℝ) :
    wilsonGap a w m (fun j => a*p j) = wilsonFixed a w m p := by
  have h (j : Fin 3) : 1-Real.cos (a*p j) = a^2/2*(p j*Real.sinc (a*p j/2))^2 := by
    by_cases hp : p j=0
    · simp [hp]
    have hx : a*p j/2 ≠ 0 := by positivity
    have hh : a*p j = 2*(a*p j/2) := by ring
    conv_lhs => rw [hh, Real.cos_two_mul]
    rw [Real.sinc_of_ne_zero hx]
    field_simp [ha,hp]
    nlinarith [Real.sin_sq_add_cos_sq (a*p j/2)]
  simp only [wilsonGap, wilsonFixed, h, ← Finset.mul_sum]
  field_simp [ha]

theorem wilson_mass_limit (w m : ℝ) (p : Fin 3 → ℝ) :
    Tendsto (fun a => wilsonFixed a w m p) (𝓝 0) (𝓝 m) := by
  have hc : Continuous (fun a => wilsonFixed a w m p) := by
    unfold wilsonFixed
    fun_prop
  simpa [wilsonFixed] using hc.continuousAt (x := (0:ℝ)) |>.tendsto

end
end MarkovScattering.ParticleRootMass
