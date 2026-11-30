import MarkovScattering.WordFivePointShape
import Mathlib.Data.Set.Card

open scoped BigOperators

namespace MarkovScattering.WordSixPointShape

open WordChain WordGeometry

private instance (S : Finset (Fin 4)) : Decidable (Interval S) := by
  unfold Interval
  infer_instance

def unitWeights (_ : Finset (Fin 4)) : ℝ := 1

def properIntervals : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0,1}, {1,2}, {2,3}, {0,1,2}, {1,2,3}}

theorem properIntervals_iff (S : Finset (Fin 4)) :
    S.Nonempty ∧ S ≠ Finset.univ ∧ Interval S ↔ S ∈ properIntervals := by
  have h : ∀ S : Finset (Fin 4),
      S.Nonempty ∧ S ≠ Finset.univ ∧ Interval S ↔ S ∈ properIntervals := by decide
  exact h S

theorem properIntervals_card : properIntervals.card = 9 := by decide

private theorem intervalTerms_univ :
    intervalTerms (Finset.univ : Finset (Fin 4)) = {{0,1}, {1,2}, {2,3}, {0,1,2}, {1,2,3}, Finset.univ} := by
  ext I
  rw [mem_intervalTerms]
  have h : ∀ I : Finset (Fin 4), I ⊆ Finset.univ ∧ 2 ≤ I.card ∧ Interval I ↔
      I ∈ ({{0,1}, {1,2}, {2,3}, {0,1,2}, {1,2,3}, Finset.univ} : Finset (Finset (Fin 4))) := by decide
  exact h I

theorem scale_unitWeights : scale unitWeights = 6 := by
  rw [scale, intervalTerms_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [unitWeights]

/-- Use the three partial sums of the adjacent coordinates as a chart. -/
def chart (p : ℝ × ℝ × ℝ) : Fin 4 → ℝ := ![p.1, p.2.1 - p.1, p.2.2 - p.2.1, 6 - p.2.2]

theorem chart_mem_slice (p : ℝ × ℝ × ℝ) : chart p ∈ slice unitWeights := by
  rw [mem_slice, scale_unitWeights]
  simp [Fin.sum_univ_succ, chart]

theorem chart_covers_slice (y : Fin 4 → ℝ) (hy : y ∈ slice unitWeights) :
    chart (y 0, y 0 + y 1, y 0 + y 1 + y 2) = y := by
  rw [mem_slice, scale_unitWeights] at hy
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hy
  change y 0 + (y 1 + (y 2 + y 3)) = 6 at hy
  funext i
  fin_cases i <;> simp [chart]
  linarith

private theorem slack_chart_0 (p : ℝ × ℝ × ℝ) :
    slack unitWeights (chart p) {0,1} = p.2.1 - 1 := by
  have hTerms : intervalTerms ({0,1} : Finset (Fin 4)) = {{0,1}} := by
    ext I
    rw [mem_intervalTerms]
    have h : ∀ I : Finset (Fin 4), I ⊆ ({0,1} : Finset (Fin 4)) ∧ 2 ≤ I.card ∧ Interval I ↔
        I ∈ ({{0,1}} : Finset (Finset (Fin 4))) := by decide
    exact h I
  rw [slack, hTerms, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  change (p.1) + (p.2.1 - p.1) - 1 = p.2.1 - 1
  ring

private theorem slack_chart_1 (p : ℝ × ℝ × ℝ) :
    slack unitWeights (chart p) {1,2} = p.2.2 - p.1 - 1 := by
  have hTerms : intervalTerms ({1,2} : Finset (Fin 4)) = {{1,2}} := by
    ext I
    rw [mem_intervalTerms]
    have h : ∀ I : Finset (Fin 4), I ⊆ ({1,2} : Finset (Fin 4)) ∧ 2 ≤ I.card ∧ Interval I ↔
        I ∈ ({{1,2}} : Finset (Finset (Fin 4))) := by decide
    exact h I
  rw [slack, hTerms, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  change (p.2.1 - p.1) + (p.2.2 - p.2.1) - 1 = p.2.2 - p.1 - 1
  ring

private theorem slack_chart_2 (p : ℝ × ℝ × ℝ) :
    slack unitWeights (chart p) {2,3} = 5 - p.2.1 := by
  have hTerms : intervalTerms ({2,3} : Finset (Fin 4)) = {{2,3}} := by
    ext I
    rw [mem_intervalTerms]
    have h : ∀ I : Finset (Fin 4), I ⊆ ({2,3} : Finset (Fin 4)) ∧ 2 ≤ I.card ∧ Interval I ↔
        I ∈ ({{2,3}} : Finset (Finset (Fin 4))) := by decide
    exact h I
  rw [slack, hTerms, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  change (p.2.2 - p.2.1) + (6 - p.2.2) - 1 = 5 - p.2.1
  ring

private theorem slack_chart_3 (p : ℝ × ℝ × ℝ) :
    slack unitWeights (chart p) {0,1,2} = p.2.2 - 3 := by
  have hTerms : intervalTerms ({0,1,2} : Finset (Fin 4)) = {{0,1}, {1,2}, {0,1,2}} := by
    ext I
    rw [mem_intervalTerms]
    have h : ∀ I : Finset (Fin 4), I ⊆ ({0,1,2} : Finset (Fin 4)) ∧ 2 ≤ I.card ∧ Interval I ↔
        I ∈ ({{0,1}, {1,2}, {0,1,2}} : Finset (Finset (Fin 4))) := by decide
    exact h I
  rw [slack, hTerms, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [chart, unitWeights]
  ring

private theorem slack_chart_4 (p : ℝ × ℝ × ℝ) :
    slack unitWeights (chart p) {1,2,3} = 3 - p.1 := by
  have hTerms : intervalTerms ({1,2,3} : Finset (Fin 4)) = {{1,2}, {2,3}, {1,2,3}} := by
    ext I
    rw [mem_intervalTerms]
    have h : ∀ I : Finset (Fin 4), I ⊆ ({1,2,3} : Finset (Fin 4)) ∧ 2 ≤ I.card ∧ Interval I ↔
        I ∈ ({{1,2}, {2,3}, {1,2,3}} : Finset (Finset (Fin 4))) := by decide
    exact h I
  rw [slack, hTerms, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [chart, unitWeights]
  ring

def sectionRegion : Set (ℝ × ℝ × ℝ) :=
  {p | affineKernel unitWeights (chart p) ∈ stochasticRegion 4}

/-- The nine inequalities in partial-sum coordinates. -/
theorem mem_sectionRegion (p : ℝ × ℝ × ℝ) :
    p ∈ sectionRegion ↔ 0 ≤ p.1 ∧ p.1 ≤ 3 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 5 ∧
      p.1 ≤ p.2.1 ∧ 3 ≤ p.2.2 ∧ p.2.2 ≤ 6 ∧ p.2.1 ≤ p.2.2 ∧ p.1 + 1 ≤ p.2.2 := by
  change ((∀ w v, 0 ≤ kernel (slack unitWeights (chart p)) (scale unitWeights) w v) ∧
    ∀ w, ∑ v, kernel (slack unitWeights (chart p)) (scale unitWeights) w v = 1) ↔ _
  have hQ := kernel_nonneg_iff_region unitWeights (chart p) (by decide)
    (fun _ _ => zero_lt_one) ((mem_slice _ _).mp (chart_mem_slice p))
  rw [hQ, and_iff_left (kernel_sum _ _)]
  constructor
  · intro h
    have hS (S : Finset (Fin 4)) (hS : S ∈ properIntervals) :
        0 ≤ slack unitWeights (chart p) S := by
      obtain ⟨hn, hp, hi⟩ := (properIntervals_iff S).mpr hS
      exact h S hn hp hi
    have h0 := hS {0} (by decide)
    have h1 := hS {1} (by decide)
    have h2 := hS {2} (by decide)
    have h3 := hS {3} (by decide)
    have h4 := hS {0,1} (by decide)
    have h5 := hS {1,2} (by decide)
    have h6 := hS {2,3} (by decide)
    have h7 := hS {0,1,2} (by decide)
    have h8 := hS {1,2,3} (by decide)
    rw [slack_singleton] at h0 h1 h2 h3
    rw [slack_chart_0] at h4
    rw [slack_chart_1] at h5
    rw [slack_chart_2] at h6
    rw [slack_chart_3] at h7
    rw [slack_chart_4] at h8
    change 0 ≤ p.1 at h0
    change 0 ≤ p.2.1 - p.1 at h1
    change 0 ≤ p.2.2 - p.2.1 at h2
    change 0 ≤ 6 - p.2.2 at h3
    exact ⟨h0, by linarith, by linarith, by linarith, by linarith, by linarith, 
      by linarith, by linarith, by linarith⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ S hn hp hi
    have hMem := (properIntervals_iff S).mp ⟨hn, hp, hi⟩
    simp only [properIntervals, Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [slack_singleton]; exact h0
    · rw [slack_singleton]; change 0 ≤ p.2.1 - p.1; linarith
    · rw [slack_singleton]; change 0 ≤ p.2.2 - p.2.1; linarith
    · rw [slack_singleton]; change 0 ≤ 6 - p.2.2; linarith
    · rw [slack_chart_0]; linarith
    · rw [slack_chart_1]; linarith
    · rw [slack_chart_2]; linarith
    · rw [slack_chart_3]; linarith
    · rw [slack_chart_4]; linarith


/-- In successive partial-sum coordinates, five vertices are on the upper plane
and nine on the three panels of the lower boundary. -/
def vertices : Set (ℝ × ℝ × ℝ) :=
  {(0,1,6), (1,1,6), (3,3,6), (3,5,6), (0,5,6), (0,1,3), (1,1,3), (2,2,3), (2,3,3), (0,3,3), (3,4,4), (3,5,5), (0,5,5), (3,3,4)}

private theorem vertices_subset_section : vertices ⊆ sectionRegion := by
  intro p hp
  simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [mem_sectionRegion]

private theorem interpolate {H : Set (ℝ × ℝ × ℝ)} (hH : Convex ℝ H)
    (f : ℝ → ℝ × ℝ × ℝ) {a b x : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b)
    (hA : f a ∈ H) (hB : f b ∈ H)
    (hf : ∀ t : ℝ, (1-t) • f a + t • f b = f ((1-t)*a+t*b)) : f x ∈ H := by
  let t := (x-a)/(b-a)
  have hd := sub_pos.mpr hab
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hp : (1-t)*a+t*b=x := by
    dsimp [t]
    field_simp [ne_of_gt hd]
    ring
  have h := (convex_iff_add_mem.mp hH) hA hB (sub_nonneg.mpr ht') ht (by ring)
  rwa [hf t, hp] at h

private theorem along_u {H : Set (ℝ × ℝ × ℝ)} (hH : Convex ℝ H) (k d l e : ℝ)
    {a b x : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b)
    (hA : (a, k*a+d, l*a+e) ∈ H) (hB : (b, k*b+d, l*b+e) ∈ H) :
    (x, k*x+d, l*x+e) ∈ H := by
  apply interpolate hH (fun s => (s, k*s+d, l*s+e)) hab ha hb hA hB
  intro t
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change (1-t)*(k*a+d)+t*(k*b+d)=k*((1-t)*a+t*b)+d; ring
    · change (1-t)*(l*a+e)+t*(l*b+e)=l*((1-t)*a+t*b)+e; ring

private theorem along_s {H : Set (ℝ × ℝ × ℝ)} (hH : Convex ℝ H) (u k d : ℝ)
    {a b x : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b)
    (hA : (u, a, k*a+d) ∈ H) (hB : (u, b, k*b+d) ∈ H) :
    (u, x, k*x+d) ∈ H := by
  apply interpolate hH (fun s => (u, s, k*s+d)) hab ha hb hA hB
  intro t
  apply Prod.ext
  · change (1-t)*u+t*u=u; ring
  · apply Prod.ext
    · rfl
    · change (1-t)*(k*a+d)+t*(k*b+d)=k*((1-t)*a+t*b)+d; ring

private theorem along_t {H : Set (ℝ × ℝ × ℝ)} (hH : Convex ℝ H) (u v : ℝ)
    {a b x : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b)
    (hA : (u, v, a) ∈ H) (hB : (u, v, b) ∈ H) :
    (u, v, x) ∈ H := by
  apply interpolate hH (fun s => (u, v, s)) hab ha hb hA hB
  intro t
  apply Prod.ext
  · change (1-t)*u+t*u=u; ring
  · apply Prod.ext
    · change (1-t)*v+t*v=v; ring
    · rfl

theorem sectionRegion_subset_convexHull : sectionRegion ⊆ convexHull ℝ vertices := by
  rintro ⟨u,s,t⟩ hp
  obtain ⟨hu,hu₃,hs₁,hs₅,hus,ht₃,ht₆,hst,hut⟩ := (mem_sectionRegion _).mp hp
  dsimp only at hu hu₃ hs₁ hs₅ hus ht₃ ht₆ hst hut
  let H := convexHull ℝ vertices
  have hH : Convex ℝ H := convex_convexHull ℝ vertices
  have hV (p : ℝ × ℝ × ℝ) (hp : p ∈ vertices) : p ∈ H := subset_convexHull ℝ vertices hp
  change (u,s,t) ∈ H
  have hTopR : (u,5,6) ∈ H := by
    simpa using along_u hH 0 5 0 6 (a := 0) (b := 3) (x := u) (by norm_num)
      (by linarith) (by linarith)
      (by convert hV (0,5,6) (by simp [vertices]) using 1; norm_num)
      (by convert hV (3,5,6) (by simp [vertices]) using 1; norm_num)
  have hTopL : (u,max 1 u,6) ∈ H := by
    by_cases h : u ≤ 1
    · rw [max_eq_left h]
      simpa using along_u hH 0 1 0 6 (a := 0) (b := 1) (x := u) (by norm_num)
        (by linarith) (by linarith)
        (by convert hV (0,1,6) (by simp [vertices]) using 1; norm_num)
        (by convert hV (1,1,6) (by simp [vertices]) using 1; norm_num)
    · rw [max_eq_right (by linarith : 1 ≤ u)]
      simpa using along_u hH 1 0 0 6 (a := 1) (b := 3) (x := u) (by norm_num)
        (by linarith) (by linarith)
        (by convert hV (1,1,6) (by simp [vertices]) using 1; norm_num)
        (by convert hV (3,3,6) (by simp [vertices]) using 1; norm_num)
  have hTop : (u,s,6) ∈ H := by
    simpa using along_s hH u 0 6 (x := s) (a := max 1 u) (b := 5)
      (max_lt (by norm_num) (by linarith)) (max_le hs₁ hus) hs₅
      (by simpa using hTopL) (by simpa using hTopR)
  let bot := max 3 (max s (u+1))
  have hBot : (u,s,bot) ∈ H := by
    by_cases hA : s ≤ 3 ∧ u ≤ 2
    · have hb : bot = 3 := max_eq_left (max_le hA.1 (by linarith [hA.2]))
      rw [hb]
      have hRight : (u,3,3) ∈ H := by
        simpa using along_u hH 0 3 0 3 (a := 0) (b := 2) (x := u) (by norm_num)
          (by linarith) (by linarith)
          (by convert hV (0,3,3) (by simp [vertices]) using 1; norm_num)
          (by convert hV (2,3,3) (by simp [vertices]) using 1; norm_num)
      have hLeft : (u,max 1 u,3) ∈ H := by
        by_cases hc : u ≤ 1
        · rw [max_eq_left hc]
          simpa using along_u hH 0 1 0 3 (a := 0) (b := 1) (x := u) (by norm_num)
            (by linarith) (by linarith)
            (by convert hV (0,1,3) (by simp [vertices]) using 1; norm_num)
            (by convert hV (1,1,3) (by simp [vertices]) using 1; norm_num)
        · rw [max_eq_right (by linarith : 1 ≤ u)]
          simpa using along_u hH 1 0 0 3 (a := 1) (b := 2) (x := u) (by norm_num)
            (by linarith) (by linarith)
            (by convert hV (1,1,3) (by simp [vertices]) using 1; norm_num)
            (by convert hV (2,2,3) (by simp [vertices]) using 1; norm_num)
      simpa using along_s hH u 0 3 (x := s) (max_lt (by norm_num) (by linarith [hA.2]))
        (max_le hs₁ hus) hA.1 (by simpa using hLeft) (by simpa using hRight)
    · by_cases hB : 3 ≤ s ∧ u+1 ≤ s
      · have hb : bot = s := by dsimp [bot]; rw [max_eq_left hB.2, max_eq_right hB.1]
        rw [hb]
        have hRight : (u,5,5) ∈ H := by
          simpa using along_u hH 0 5 0 5 (a := 0) (b := 3) (x := u) (by norm_num)
            (by linarith) (by linarith)
            (by convert hV (0,5,5) (by simp [vertices]) using 1; norm_num)
            (by convert hV (3,5,5) (by simp [vertices]) using 1; norm_num)
        have hLeft : (u,max 3 (u+1),max 3 (u+1)) ∈ H := by
          by_cases hc : u ≤ 2
          · have hh : max 3 (u+1) = 3 := max_eq_left (by linarith)
            rw [hh]
            simpa using along_u hH 0 3 0 3 (a := 0) (b := 2) (x := u) (by norm_num)
              (by linarith) (by linarith)
              (by convert hV (0,3,3) (by simp [vertices]) using 1; norm_num)
              (by convert hV (2,3,3) (by simp [vertices]) using 1; norm_num)
          · have hh : max 3 (u+1) = u+1 := max_eq_right (by linarith)
            rw [hh]
            simpa using along_u hH 1 1 1 1 (a := 2) (b := 3) (x := u) (by norm_num)
              (by linarith) (by linarith)
              (by convert hV (2,3,3) (by simp [vertices]) using 1; norm_num)
              (by convert hV (3,4,4) (by simp [vertices]) using 1; norm_num)
        simpa using along_s hH u 1 0 (x := s) (max_lt (by norm_num) (by linarith))
          (max_le hB.1 hB.2) hs₅ (by simpa using hLeft) (by simpa using hRight)
      · have hu₂ : 2 ≤ u := by
          by_contra! hh
          have hs₃ : 3 < s := lt_of_not_ge (fun h => hA ⟨h, hh.le⟩)
          exact hB ⟨hs₃.le, by linarith⟩
        have hsU : s ≤ u+1 := by
          by_contra! hh
          exact hB ⟨by linarith, hh.le⟩
        have hb : bot = u+1 := by dsimp [bot]; rw [max_eq_right hsU, max_eq_right (by linarith)]
        rw [hb]
        have hLeft : (u,u,u+1) ∈ H := by
          simpa using along_u hH 1 0 1 1 (a := 2) (b := 3) (x := u) (by norm_num)
            (by linarith) (by linarith)
            (by convert hV (2,2,3) (by simp [vertices]) using 1; norm_num)
            (by convert hV (3,3,4) (by simp [vertices]) using 1; norm_num)
        have hRight : (u,u+1,u+1) ∈ H := by
          simpa using along_u hH 1 1 1 1 (a := 2) (b := 3) (x := u) (by norm_num)
            (by linarith) (by linarith)
            (by convert hV (2,3,3) (by simp [vertices]) using 1; norm_num)
            (by convert hV (3,4,4) (by simp [vertices]) using 1; norm_num)
        simpa using along_s hH u 0 (u+1) (x := s) (by linarith : u < u+1) hus hsU
          (by simpa using hLeft) (by simpa using hRight)
  exact along_t hH u s (x := t) (max_lt (by norm_num) (max_lt (by linarith) (by linarith)))
    (max_le ht₃ (max_le hst hut)) ht₆ hBot hTop



private def geometricSlack (p : ℝ × ℝ × ℝ) : Fin 9 → ℝ :=
  ![p.1, 3 - p.1, p.2.1 - 1, 5 - p.2.1, p.2.1 - p.1,
    p.2.2 - 3, 6 - p.2.2, p.2.2 - p.2.1, p.2.2 - p.1 - 1]

private theorem mem_section_iff_slacks (p : ℝ × ℝ × ℝ) :
    p ∈ sectionRegion ↔ ∀ i, 0 ≤ geometricSlack p i := by
  rw [mem_sectionRegion]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ i
    fin_cases i <;> simp [geometricSlack] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    dsimp [geometricSlack] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h0, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

private theorem geometricSlack_combo (x y : ℝ × ℝ × ℝ) (a b : ℝ) (hab : a+b=1) (i : Fin 9) :
    geometricSlack (a • x + b • y) i = a * geometricSlack x i + b * geometricSlack y i := by
  fin_cases i <;> simp [geometricSlack, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> nlinarith only [hab]

theorem convex_sectionRegion : Convex ℝ sectionRegion := by
  apply convex_iff_add_mem.mpr
  intro x hx y hy a b ha hb hab
  apply (mem_section_iff_slacks _).mpr
  intro i
  rw [geometricSlack_combo x y a b hab i]
  exact add_nonneg (mul_nonneg ha ((mem_section_iff_slacks _).mp hx i))
    (mul_nonneg hb ((mem_section_iff_slacks _).mp hy i))

/-- The six-point stochastic section is the hull of the fourteen listed points. -/
theorem sectionRegion_eq_convexHull : sectionRegion = convexHull ℝ vertices :=
  Set.Subset.antisymm sectionRegion_subset_convexHull (convexHull_min vertices_subset_section convex_sectionRegion)

/-- All fourteen listed points are extreme, and no other point is extreme. -/
theorem extremePoints_sectionRegion : sectionRegion.extremePoints ℝ = vertices := by
  apply Set.Subset.antisymm
  · rw [sectionRegion_eq_convexHull]
    exact extremePoints_convexHull_subset
  · intro p hp
    refine ⟨vertices_subset_section hp, ?_⟩
    intro x hx y hy hSegment
    rw [openSegment_eq_image] at hSegment
    obtain ⟨r, hr, he⟩ := hSegment
    have hZero (i : Fin 9) (h : geometricSlack p i = 0) : geometricSlack x i = 0 := by
      have hEq := congrArg (fun q => geometricSlack q i) he
      change geometricSlack ((1 - r) • x + r • y) i = geometricSlack p i at hEq
      rw [geometricSlack_combo x y (1-r) r (by ring), h] at hEq
      have hx₀ := (mem_section_iff_slacks _).mp hx i
      have hy₀ := (mem_section_iff_slacks _).mp hy i
      by_contra! hn
      have hx₁ := mul_pos (sub_pos.mpr hr.2) (lt_of_le_of_ne hx₀ (Ne.symm hn))
      have hy₁ := mul_nonneg hr.1.le hy₀
      linarith
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := hZero 0 rfl
      have h2 := hZero 2 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h6 := hZero 6 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 0
        dsimp [geometricSlack] at h0 h2 h6
        linarith
      · apply Prod.ext
        · change x.2.1 = 1
          dsimp [geometricSlack] at h0 h2 h6
          linarith
        · change x.2.2 = 6
          dsimp [geometricSlack] at h0 h2 h6
          linarith
    · have h2 := hZero 2 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h4 := hZero 4 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h6 := hZero 6 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 1
        dsimp [geometricSlack] at h2 h4 h6
        linarith
      · apply Prod.ext
        · change x.2.1 = 1
          dsimp [geometricSlack] at h2 h4 h6
          linarith
        · change x.2.2 = 6
          dsimp [geometricSlack] at h2 h4 h6
          linarith
    · have h1 := hZero 1 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h4 := hZero 4 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h6 := hZero 6 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 3
        dsimp [geometricSlack] at h1 h4 h6
        linarith
      · apply Prod.ext
        · change x.2.1 = 3
          dsimp [geometricSlack] at h1 h4 h6
          linarith
        · change x.2.2 = 6
          dsimp [geometricSlack] at h1 h4 h6
          linarith
    · have h1 := hZero 1 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h3 := hZero 3 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h6 := hZero 6 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 3
        dsimp [geometricSlack] at h1 h3 h6
        linarith
      · apply Prod.ext
        · change x.2.1 = 5
          dsimp [geometricSlack] at h1 h3 h6
          linarith
        · change x.2.2 = 6
          dsimp [geometricSlack] at h1 h3 h6
          linarith
    · have h0 := hZero 0 rfl
      have h3 := hZero 3 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h6 := hZero 6 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 0
        dsimp [geometricSlack] at h0 h3 h6
        linarith
      · apply Prod.ext
        · change x.2.1 = 5
          dsimp [geometricSlack] at h0 h3 h6
          linarith
        · change x.2.2 = 6
          dsimp [geometricSlack] at h0 h3 h6
          linarith
    · have h0 := hZero 0 rfl
      have h2 := hZero 2 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h5 := hZero 5 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 0
        dsimp [geometricSlack] at h0 h2 h5
        linarith
      · apply Prod.ext
        · change x.2.1 = 1
          dsimp [geometricSlack] at h0 h2 h5
          linarith
        · change x.2.2 = 3
          dsimp [geometricSlack] at h0 h2 h5
          linarith
    · have h2 := hZero 2 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h4 := hZero 4 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h5 := hZero 5 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 1
        dsimp [geometricSlack] at h2 h4 h5
        linarith
      · apply Prod.ext
        · change x.2.1 = 1
          dsimp [geometricSlack] at h2 h4 h5
          linarith
        · change x.2.2 = 3
          dsimp [geometricSlack] at h2 h4 h5
          linarith
    · have h4 := hZero 4 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h5 := hZero 5 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h8 := hZero 8 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 2
        dsimp [geometricSlack] at h4 h5 h8
        linarith
      · apply Prod.ext
        · change x.2.1 = 2
          dsimp [geometricSlack] at h4 h5 h8
          linarith
        · change x.2.2 = 3
          dsimp [geometricSlack] at h4 h5 h8
          linarith
    · have h5 := hZero 5 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h7 := hZero 7 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h8 := hZero 8 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 2
        dsimp [geometricSlack] at h5 h7 h8
        linarith
      · apply Prod.ext
        · change x.2.1 = 3
          dsimp [geometricSlack] at h5 h7 h8
          linarith
        · change x.2.2 = 3
          dsimp [geometricSlack] at h5 h7 h8
          linarith
    · have h0 := hZero 0 rfl
      have h5 := hZero 5 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h7 := hZero 7 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 0
        dsimp [geometricSlack] at h0 h5 h7
        linarith
      · apply Prod.ext
        · change x.2.1 = 3
          dsimp [geometricSlack] at h0 h5 h7
          linarith
        · change x.2.2 = 3
          dsimp [geometricSlack] at h0 h5 h7
          linarith
    · have h1 := hZero 1 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h7 := hZero 7 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h8 := hZero 8 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 3
        dsimp [geometricSlack] at h1 h7 h8
        linarith
      · apply Prod.ext
        · change x.2.1 = 4
          dsimp [geometricSlack] at h1 h7 h8
          linarith
        · change x.2.2 = 4
          dsimp [geometricSlack] at h1 h7 h8
          linarith
    · have h1 := hZero 1 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h3 := hZero 3 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h7 := hZero 7 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 3
        dsimp [geometricSlack] at h1 h3 h7
        linarith
      · apply Prod.ext
        · change x.2.1 = 5
          dsimp [geometricSlack] at h1 h3 h7
          linarith
        · change x.2.2 = 5
          dsimp [geometricSlack] at h1 h3 h7
          linarith
    · have h0 := hZero 0 rfl
      have h3 := hZero 3 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h7 := hZero 7 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 0
        dsimp [geometricSlack] at h0 h3 h7
        linarith
      · apply Prod.ext
        · change x.2.1 = 5
          dsimp [geometricSlack] at h0 h3 h7
          linarith
        · change x.2.2 = 5
          dsimp [geometricSlack] at h0 h3 h7
          linarith
    · have h1 := hZero 1 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h4 := hZero 4 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      have h8 := hZero 8 (by first | rfl | (dsimp [geometricSlack]; norm_num))
      apply Prod.ext
      · change x.1 = 3
        dsimp [geometricSlack] at h1 h4 h8
        linarith
      · apply Prod.ext
        · change x.2.1 = 3
          dsimp [geometricSlack] at h1 h4 h8
          linarith
        · change x.2.2 = 4
          dsimp [geometricSlack] at h1 h4 h8
          linarith



private def vertexCoordinates : Finset (ℕ × ℕ × ℕ) :=
  {(0,1,6), (1,1,6), (3,3,6), (3,5,6), (0,5,6), (0,1,3), (1,1,3), (2,2,3), (2,3,3), (0,3,3), (3,4,4), (3,5,5), (0,5,5), (3,3,4)}

private def realCoordinates : (ℕ × ℕ × ℕ) ↪ ℝ × ℝ × ℝ where
  toFun p := ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))
  inj' := by
    intro x y h
    exact Prod.ext (Nat.cast_injective (congrArg Prod.fst h)) (Prod.ext
      (Nat.cast_injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h))
      (Nat.cast_injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)))

/-- The geometric vertex count of the six-point stochastic section. -/
theorem extremePoints_card : (sectionRegion.extremePoints ℝ).ncard = 14 := by
  rw [extremePoints_sectionRegion]
  have h : vertices = (↑(vertexCoordinates.map realCoordinates) : Set (ℝ × ℝ × ℝ)) := by
    simp [vertices, vertexCoordinates, Finset.map_insert, Finset.map_singleton,
      realCoordinates, Function.Embedding.coeFn_mk]
  rw [h, Set.ncard_coe_finset, Finset.card_map]
  decide


end MarkovScattering.WordSixPointShape
