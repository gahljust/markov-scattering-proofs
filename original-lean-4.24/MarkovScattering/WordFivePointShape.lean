import MarkovScattering.WordAffineSlice
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace MarkovScattering.WordFivePointShape

open WordChain WordGeometry

private instance (S : Finset (Fin 3)) : Decidable (Interval S) := by
  unfold Interval
  infer_instance

/-- The fixed unit interval weights of the five-point slice. -/
def unitWeights (_ : Finset (Fin 3)) : ℝ := 1

private def properIntervals : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, {1, 2}}

private theorem properIntervals_iff (S : Finset (Fin 3)) :
    S.Nonempty ∧ S ≠ Finset.univ ∧ Interval S ↔ S ∈ properIntervals := by
  have h : ∀ S : Finset (Fin 3),
      S.Nonempty ∧ S ≠ Finset.univ ∧ Interval S ↔ S ∈ properIntervals := by decide
  exact h S

private theorem intervalTerms_univ :
    intervalTerms (Finset.univ : Finset (Fin 3)) = {{0,1}, {1,2}, Finset.univ} := by
  ext I
  rw [mem_intervalTerms]
  have h : ∀ I : Finset (Fin 3),
      I ⊆ Finset.univ ∧ 2 ≤ I.card ∧ Interval I ↔
        I ∈ ({{0,1}, {1,2}, Finset.univ} : Finset (Finset (Fin 3))) := by decide
  exact h I

private theorem intervalTerms_left :
    intervalTerms ({0,1} : Finset (Fin 3)) = {{0,1}} := by
  ext I
  rw [mem_intervalTerms]
  have h : ∀ I : Finset (Fin 3),
      I ⊆ ({0,1} : Finset (Fin 3)) ∧ 2 ≤ I.card ∧ Interval I ↔
        I ∈ ({{0,1}} : Finset (Finset (Fin 3))) := by decide
  exact h I

private theorem intervalTerms_right :
    intervalTerms ({1,2} : Finset (Fin 3)) = {{1,2}} := by
  ext I
  rw [mem_intervalTerms]
  have h : ∀ I : Finset (Fin 3),
      I ⊆ ({1,2} : Finset (Fin 3)) ∧ 2 ≤ I.card ∧ Interval I ↔
        I ∈ ({{1,2}} : Finset (Finset (Fin 3))) := by decide
  exact h I

theorem scale_unitWeights : scale unitWeights = 3 := by
  rw [scale, intervalTerms_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [unitWeights]

/-- The free coordinates are the first two adjacent weights. -/
def chart (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, 3 - p.1 - p.2]

theorem chart_mem_slice (p : ℝ × ℝ) : chart p ∈ slice unitWeights := by
  rw [mem_slice, scale_unitWeights]
  simp [Fin.sum_univ_succ, chart]

theorem chart_covers_slice (y : Fin 3 → ℝ) (hy : y ∈ slice unitWeights) :
    chart (y 0, y 1) = y := by
  rw [mem_slice, scale_unitWeights] at hy
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hy
  change y 0 + (y 1 + y 2) = 3 at hy
  funext i
  fin_cases i <;> first | rfl | (change 3 - y 0 - y 1 = y 2; linarith [hy])

private theorem slack_chart_left (p : ℝ × ℝ) :
    slack unitWeights (chart p) {0,1} = p.1 + p.2 - 1 := by
  rw [slack, intervalTerms_left, Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_singleton]
  rfl

private theorem slack_chart_right (p : ℝ × ℝ) :
    slack unitWeights (chart p) {1,2} = 2 - p.1 := by
  rw [slack, intervalTerms_right, Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_singleton]
  change p.2 + (3 - p.1 - p.2) - 1 = 2 - p.1
  ring

/-- The stochastic section in the affine two-coordinate chart. -/
def sectionRegion : Set (ℝ × ℝ) :=
  {p | affineKernel unitWeights (chart p) ∈ stochasticRegion 3}

theorem mem_sectionRegion (p : ℝ × ℝ) :
    p ∈ sectionRegion ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 2 ∧ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 3 := by
  change ((∀ w v, 0 ≤ kernel (slack unitWeights (chart p)) (scale unitWeights) w v) ∧
    ∀ w, ∑ v, kernel (slack unitWeights (chart p)) (scale unitWeights) w v = 1) ↔ _
  have hQ := kernel_nonneg_iff_region unitWeights (chart p) (by decide)
    (fun _ _ => zero_lt_one) ((mem_slice _ _).mp (chart_mem_slice p))
  rw [hQ, and_iff_left (kernel_sum _ _)]
  constructor
  · intro h
    have hS (S : Finset (Fin 3)) (hS : S ∈ properIntervals) :
        0 ≤ slack unitWeights (chart p) S := by
      obtain ⟨hn, hp, hi⟩ := (properIntervals_iff S).mpr hS
      exact h S hn hp hi
    have h0 := hS {0} (by decide)
    have h1 := hS {1} (by decide)
    have h2 := hS {2} (by decide)
    have hl := hS {0,1} (by decide)
    have hr := hS {1,2} (by decide)
    rw [slack_singleton] at h0 h1 h2
    rw [slack_chart_left] at hl
    rw [slack_chart_right] at hr
    change 0 ≤ p.1 at h0
    change 0 ≤ p.2 at h1
    change 0 ≤ 3 - p.1 - p.2 at h2
    exact ⟨h0, h1, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, hL, hU⟩ S hn hp hi
    have hMem := (properIntervals_iff S).mp ⟨hn, hp, hi⟩
    change S ∈ properIntervals at hMem
    simp only [properIntervals, Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · rw [slack_singleton]; exact h0
    · rw [slack_singleton]; exact h1
    · rw [slack_singleton]; change 0 ≤ 3 - p.1 - p.2; linarith
    · rw [slack_chart_left]; linarith
    · rw [slack_chart_right]; linarith

/-- The five candidate vertices in cyclic order. -/
def vertices : Set (ℝ × ℝ) := {(0,1), (0,3), (2,1), (2,0), (1,0)}

private theorem vertices_subset_section : vertices ⊆ sectionRegion := by
  intro p hp
  simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [mem_sectionRegion]

theorem convex_sectionRegion : Convex ℝ sectionRegion := by
  apply convex_iff_add_mem.mpr
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hx₁, hx₂, hxL, hxU⟩ := (mem_sectionRegion x).mp hx
  obtain ⟨hy₀, hy₁, hy₂, hyL, hyU⟩ := (mem_sectionRegion y).mp hy
  apply (mem_sectionRegion _).mpr
  change 0 ≤ a * x.1 + b * y.1 ∧ 0 ≤ a * x.2 + b * y.2 ∧
    a * x.1 + b * y.1 ≤ 2 ∧ 1 ≤ (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ∧
      (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ≤ 3
  refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀),
    add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁), ?_, ?_, ?_⟩
  · nlinarith only [hab, mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb]
  · nlinarith only [hab, mul_le_mul_of_nonneg_left hxL ha, mul_le_mul_of_nonneg_left hyL hb]
  · nlinarith only [hab, mul_le_mul_of_nonneg_left hxU ha, mul_le_mul_of_nonneg_left hyU hb]

private theorem convex_combo {s : Set (ℝ × ℝ)} (h : Convex ℝ s) {x y z : ℝ × ℝ}
    (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h₀ : a * x.1 + b * y.1 = z.1)
    (h₁ : a * x.2 + b * y.2 = z.2) : z ∈ s := by
  have hEq : a • x + b • y = z := Prod.ext h₀ h₁
  exact hEq ▸ (convex_iff_add_mem.mp h) hx hy ha hb hab

/-- The charted five-point stochastic section is exactly the convex hull of its
five listed vertices. The proof uses its vertical segments, with both endpoints
constructed from edges between those vertices. -/
theorem sectionRegion_eq_convexHull : sectionRegion = convexHull ℝ vertices := by
  apply Set.Subset.antisymm _ (convexHull_min vertices_subset_section convex_sectionRegion)
  intro p hp
  obtain ⟨hu₀, hv₀, hu₂, hL, hU⟩ := (mem_sectionRegion p).mp hp
  let H := convexHull ℝ vertices
  have hConvex : Convex ℝ H := convex_convexHull ℝ vertices
  have hV (q : ℝ × ℝ) (hq : q ∈ vertices) : q ∈ H := subset_convexHull ℝ vertices hq
  have hTop : (p.1, 3 - p.1) ∈ H := by
    apply convex_combo hConvex (hV (0,3) (by simp [vertices])) (hV (2,1) (by simp [vertices]))
      (a := 1 - p.1 / 2) (b := p.1 / 2) <;> try dsimp
    · linarith
    · linarith
    · ring
    · ring
    · ring
  let bottom := max 0 (1 - p.1)
  have hBottom : (p.1, bottom) ∈ H := by
    by_cases hu₁ : p.1 ≤ 1
    · have he : bottom = 1 - p.1 := max_eq_right (by linarith)
      rw [he]
      apply convex_combo hConvex (hV (0,1) (by simp [vertices])) (hV (1,0) (by simp [vertices]))
        (a := 1 - p.1) (b := p.1) <;> try dsimp
      · linarith
      · exact hu₀
      · ring
      · ring
      · ring
    · have he : bottom = 0 := max_eq_left (by linarith)
      rw [he]
      apply convex_combo hConvex (hV (1,0) (by simp [vertices])) (hV (2,0) (by simp [vertices]))
        (a := 2 - p.1) (b := p.1 - 1) <;> try dsimp
      · linarith
      · linarith
      · ring
      · ring
      · ring
  have hBelow : bottom ≤ p.2 := max_le hv₀ (by linarith)
  have hAbove : p.2 ≤ 3 - p.1 := by linarith
  have hDen : 0 < 3 - p.1 - bottom := by
    apply sub_pos.mpr
    exact max_lt (by linarith) (by linarith)
  let t := (p.2 - bottom) / (3 - p.1 - bottom)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hBelow) hDen.le
  have ht₁ : t ≤ 1 := (div_le_one hDen).mpr (by linarith)
  apply convex_combo hConvex hBottom hTop (a := 1 - t) (b := t)
    (sub_nonneg.mpr ht₁) ht₀ (by ring)
  · dsimp
    ring
  · change (1 - t) * bottom + t * (3 - p.1) = p.2
    dsimp [t]
    field_simp [ne_of_gt hDen]
    ring

private theorem zero_of_convex_zero {t x y : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : (1 - t) * x + t * y = 0) : x = 0 := by
  by_contra! hne
  have hp := mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne hx (Ne.symm hne))
  have hpy := mul_nonneg ht.1.le hy
  linarith

/-- The section has exactly the five claimed extreme points. Each listed point
has two binding inequalities that fix it, and the convex hull excludes any
additional extreme point. -/
theorem extremePoints_sectionRegion : sectionRegion.extremePoints ℝ = vertices := by
  apply Set.Subset.antisymm
  · rw [sectionRegion_eq_convexHull]
    exact extremePoints_convexHull_subset
  · intro p hp
    refine ⟨vertices_subset_section hp, ?_⟩
    intro x hx y hy hxy
    rw [openSegment_eq_image] at hxy
    obtain ⟨t, ht, hEq⟩ := hxy
    have hEq₀ : (1-t) * x.1 + t * y.1 = p.1 := congrArg Prod.fst hEq
    have hEq₁ : (1-t) * x.2 + t * y.2 = p.2 := congrArg Prod.snd hEq
    obtain ⟨hx₀, hx₁, hx₂, hxL, hxU⟩ := (mem_sectionRegion x).mp hx
    obtain ⟨hy₀, hy₁, hy₂, hyL, hyU⟩ := (mem_sectionRegion y).mp hy
    have zeroX (h : p.1 = 0) : x.1 = 0 :=
      zero_of_convex_zero ht hx₀ hy₀ (hEq₀.trans h)
    have zeroY (h : p.2 = 0) : x.2 = 0 :=
      zero_of_convex_zero ht hx₁ hy₁ (hEq₁.trans h)
    have rightX (h : p.1 = 2) : x.1 = 2 := by
      have he : (1 - t) * (2 - x.1) + t * (2 - y.1) = 0 := by
        nlinarith only [hEq₀, h]
      exact sub_eq_zero.mp (zero_of_convex_zero ht (sub_nonneg.mpr hx₂) (sub_nonneg.mpr hy₂) he) |>.symm
    have lowSum (h : p.1 + p.2 = 1) : x.1 + x.2 = 1 := by
      have he : (1 - t) * (x.1 + x.2 - 1) + t * (y.1 + y.2 - 1) = 0 := by
        nlinarith only [hEq₀, hEq₁, h]
      exact sub_eq_zero.mp (zero_of_convex_zero ht (sub_nonneg.mpr hxL) (sub_nonneg.mpr hyL) he)
    have highSum (h : p.1 + p.2 = 3) : x.1 + x.2 = 3 := by
      have he : (1 - t) * (3 - (x.1 + x.2)) + t * (3 - (y.1 + y.2)) = 0 := by
        nlinarith only [hEq₀, hEq₁, h]
      exact sub_eq_zero.mp (zero_of_convex_zero ht (sub_nonneg.mpr hxU) (sub_nonneg.mpr hyU) he) |>.symm
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact Prod.ext (zeroX rfl) (by dsimp; linarith [zeroX rfl, lowSum (by norm_num)])
    · exact Prod.ext (zeroX rfl) (by dsimp; linarith [zeroX rfl, highSum (by norm_num)])
    · exact Prod.ext (rightX rfl) (by dsimp; linarith [rightX rfl, highSum (by norm_num)])
    · exact Prod.ext (rightX rfl) (zeroY rfl)
    · exact Prod.ext (by dsimp; linarith [zeroY rfl, lowSum (by norm_num)]) (zeroY rfl)

end MarkovScattering.WordFivePointShape
