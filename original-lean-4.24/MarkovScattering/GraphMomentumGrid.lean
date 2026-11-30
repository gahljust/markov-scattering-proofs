import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Uniform finite momentum grids converge to normalized integration on a
momentum torus of any finite dimension. Fourier polynomials become exact
at a finite resolution. -/

namespace MarkovScattering.GraphMomentum.Grid
noncomputable section
open MeasureTheory Filter Topology UnitAddTorus AddCircle
open scoped BigOperators
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Resolution k has k+1 points in each loop variable. -/
def average (k : ℕ) (f : C(UnitAddTorus d, ℂ)) : ℂ :=
  (∑ q : d → ZMod (k+1), f (fun i => ZMod.toAddCircle (q i))) /
    (Fintype.card (d → ZMod (k+1)) : ℂ)

def haar (f : C(UnitAddTorus d, ℂ)) : ℂ := ∫ x, f x

private theorem fourier_grid (k : ℕ) (z : ℤ) (j : ZMod (k+1)) :
    fourier z (ZMod.toAddCircle j) = ZMod.stdAddChar ((z : ZMod (k+1))*j) := by
  rw [fourier_apply,← map_zsmul,ZMod.stdAddChar_apply,zsmul_eq_mul]
  rfl

private theorem mode_sum (k : ℕ) (z : ℤ) :
    (∑ j : ZMod (k+1), fourier z (ZMod.toAddCircle j)) =
      if (z : ZMod (k+1)) = 0 then ((k+1 : ℕ) : ℂ) else 0 := by
  simp_rw [fourier_grid]
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (k+1) h)

/-- A grid aliases exactly the integer frequencies divisible by its size in
every loop coordinate. -/
theorem average_mode (k : ℕ) (z : d → ℤ) :
    average k (mFourier z) = if ∀ i, (z i : ZMod (k+1)) = 0 then 1 else 0 := by
  classical
  unfold average
  simp only [mFourier,ContinuousMap.coe_mk]
  rw [← Fintype.prod_sum (fun (i : d) (j : ZMod (k+1)) => fourier (z i) (ZMod.toAddCircle j))]
  simp_rw [mode_sum]
  split_ifs with h
  · simp [h,ZMod.card]
    apply div_self
    apply pow_ne_zero
    exact_mod_cast Nat.succ_ne_zero k
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),zero_div]

omit [DecidableEq d] in
private theorem haar_mode (z : d → ℤ) :
    haar (mFourier z) = if z=0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) (0 : d → ℤ) z
  simpa [haar,ContinuousMap.inner_toLp,mFourier_zero,eq_comm] using h

theorem eventual_mode (z : d → ℤ) :
    ∀ᶠ k in atTop, average k (mFourier z) = haar (mFourier z) := by
  classical
  simp_rw [average_mode,haar_mode]
  by_cases hz : z=0
  · simp [hz]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  change z i ≠ 0 at hi
  filter_upwards [eventually_ge_atTop (z i).natAbs] with k hk
  have hn : ¬∀ j, (z j : ZMod (k+1)) = 0 := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h i)
    have hl := Int.natAbs_le_of_dvd_ne_zero hd hi
    simp at hl
    omega
  simp [hn,hz]

private theorem average_add (k : ℕ) (f g : C(UnitAddTorus d,ℂ)) :
    average k (f+g) = average k f + average k g := by
  simp [average,Finset.sum_add_distrib,add_div]

omit [DecidableEq d] in
private theorem haar_add (f g : C(UnitAddTorus d,ℂ)) : haar (f+g) = haar f + haar g := by
  exact integral_add (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem average_smul (k : ℕ) (c : ℂ) (f : C(UnitAddTorus d,ℂ)) :
    average k (c • f) = c * average k f := by
  simp [average,← Finset.mul_sum,mul_div_assoc]

omit [DecidableEq d] in
private theorem haar_smul (c : ℂ) (f : C(UnitAddTorus d,ℂ)) : haar (c • f) = c * haar f :=
  integral_const_mul c _

theorem eventual_polynomial (f : C(UnitAddTorus d,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range (mFourier (d := d)))) :
    ∀ᶠ k in atTop, average k f = haar f := by
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨z,rfl⟩ := hf; exact eventual_mode z
  | zero => simp [average,haar]
  | add f g _ _ hf hg =>
    filter_upwards [hf,hg] with k hf hg
    rw [average_add,haar_add,hf,hg]
  | smul c f _ hf =>
    filter_upwards [hf] with k hk
    rw [average_smul,haar_smul,hk]

private theorem average_bound (k : ℕ) (f : C(UnitAddTorus d,ℂ)) : ‖average k f‖ ≤ ‖f‖ := by
  unfold average
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _q : d → ZMod (k+1), ‖f‖ := Finset.sum_le_sum (fun q _ => f.norm_coe_le_norm _)
    _ = _ := by simp [mul_comm]

omit [DecidableEq d] in
private theorem haar_bound (f : C(UnitAddTorus d,ℂ)) : ‖haar f‖ ≤ ‖f‖ := by
  simpa [haar] using norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
    (ae_of_all _ (fun x => f.norm_coe_le_norm x))

/-- A true analytic limit for every continuous compact-momentum integrand. -/
theorem average_tendsto (f : C(UnitAddTorus d,ℂ)) :
    Tendsto (fun k => average k f) atTop (𝓝 (haar f)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S := Submodule.span ℂ (Set.range (mFourier (d := d)))
  have hcl : f ∈ closure (S : Set C(UnitAddTorus d,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hcl (ε/3) (by positivity)
  filter_upwards [eventual_polynomial g hg] with k hk
  have hga : average k f - average k g = average k (f-g) := by
    rw [sub_eq_iff_eq_add,← average_add,sub_add_cancel]
  have hgh : haar g - haar f = haar (g-f) := by
    rw [sub_eq_iff_eq_add,← haar_add,sub_add_cancel]
  have h₁ : dist (average k f) (average k g) ≤ dist f g := by
    simpa only [dist_eq_norm,hga] using (average_bound k (f-g))
  have h₂ : dist (haar g) (haar f) ≤ dist f g := by
    rw [dist_eq_norm,hgh,dist_comm,dist_eq_norm]
    exact haar_bound _
  calc
    dist (average k f) (haar f) ≤ dist (average k f) (average k g) + dist (average k g) (haar f) :=
      dist_triangle _ _ _
    _ < ε := by rw [hk] at *; linarith

end
end MarkovScattering.GraphMomentum.Grid
