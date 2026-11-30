import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A lossless complex linear port rule compatible with merging probability
labels and calibrated by the equal-half swap must be the reflection in the
constant function. All probabilities in a row are positive real numbers. -/

open scoped BigOperators ComplexConjugate

namespace MarkovScattering.PortRefinementRigidity

noncomputable section

structure Row (α : Type) [Fintype α] where
  weight : α → ℝ
  pos : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1

def mean {α : Type} [Fintype α] (p : Row α) (f : α → ℂ) : ℂ :=
  ∑ i, (p.weight i : ℂ) * f i

def weightedInner {α : Type} [Fintype α] (p : Row α) (f g : α → ℂ) : ℂ :=
  ∑ i, (p.weight i : ℂ) * conj (f i) * g i

def binary (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) : Row (Fin 2) where
  weight := ![x, 1 - x]
  pos i := by
    fin_cases i
    · exact hx
    · exact sub_pos.mpr hx₁
  total := by
    rw [Fin.sum_univ_two]
    change x + (1 - x) = 1
    ring

def halfRow : Row (Fin 2) := binary (1 / 2) (by norm_num) (by norm_num)

def flip : Fin 2 → Fin 2 := ![1, 0]

/-- Merging sends each fine label to its block and adds all weights in a block.
Pullback by this map is the embedding of block-constant functions. -/
def Merges {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (p : Row α) (q : Row β) (π : α → β) : Prop :=
  ∀ j, q.weight j = ∑ i ∈ Finset.univ.filter (fun i => π i = j), p.weight i

/-- The assumptions are complex linearity, preservation of the weighted inner
product, compatibility with every merging, and the equal-half swap. -/
structure Family where
  coin : {α : Type} → [Fintype α] → Row α → (α → ℂ) →ₗ[ℂ] (α → ℂ)
  lossless : ∀ {α : Type} [Fintype α] (p : Row α) (f g : α → ℂ),
    weightedInner p (coin p f) (coin p g) = weightedInner p f g
  intertwine : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (p : Row α) (q : Row β) (π : α → β), Merges p q π →
    ∀ f, coin p (f ∘ π) = (coin q f) ∘ π
  half_swap : ∀ f, coin halfRow f = f ∘ flip

namespace Family

variable (C : Family)

private def singleton : Row Unit where
  weight _ := 1
  pos _ := zero_lt_one
  total := by simp

private theorem merges_singleton {α : Type} [Fintype α] (p : Row α) :
    Merges p singleton (fun _ => ()) := by
  intro j
  cases j
  simp [singleton, p.total]

/-- Merging to one label and using the half swap fixes constants on every row. -/
theorem coin_one {α : Type} [Fintype α] (p : Row α) : C.coin p 1 = 1 := by
  have h := congrFun
    (C.intertwine halfRow singleton (fun _ => ()) (merges_singleton halfRow) 1) 0
  change C.coin halfRow 1 0 = C.coin singleton 1 () at h
  rw [C.half_swap] at h
  change 1 = _ at h
  exact (C.intertwine p singleton (fun _ => ()) (merges_singleton p) 1).trans
    (funext fun _ => h.symm)

/-- The indicator of label zero in a two-label row. -/
def firstLabel : Fin 2 → ℂ := ![1, 0]

private def testRow (x : ℝ) (hx : 0 < x) (hx₂ : x < 1 / 2) : Row (Fin 3) where
  weight := ![x, 1 / 2 - x, 1 / 2]
  pos i := by
    fin_cases i
    · exact hx
    · exact sub_pos.mpr hx₂
    · norm_num
  total := by
    rw [Fin.sum_univ_three]
    change x + (1 / 2 - x) + 1 / 2 = 1
    ring

private def firstBlock : Fin 3 → Fin 2 := ![0, 1, 1]
private def halfBlock : Fin 3 → Fin 2 := ![0, 0, 1]

private theorem merges_first (x : ℝ) (hx : 0 < x) (hx₂ : x < 1 / 2) :
    Merges (testRow x hx hx₂) (binary x hx (by linarith)) firstBlock := by
  intro j
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases j
  · simp [testRow, binary, firstBlock, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · simp [testRow, binary, firstBlock, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    ring

private theorem merges_half (x : ℝ) (hx : 0 < x) (hx₂ : x < 1 / 2) :
    Merges (testRow x hx hx₂) halfRow halfBlock := by
  intro j
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases j
  · norm_num [testRow, halfRow, binary, halfBlock, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [testRow, halfRow, binary, halfBlock, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- In the three-cell row, the equal-half swap carries the first two cells'
indicator to the last cell. Testing its inner product against the first
cell's indicator forces the outside binary coefficient to be twice its mass. -/
theorem binaryOutside_small (x : ℝ) (hx : 0 < x) (hx₂ : x < 1 / 2) :
    C.coin (binary x hx (by linarith)) firstLabel 1 = 2 * (x : ℂ) := by
  let p := testRow x hx hx₂
  let q := binary x hx (by linarith)
  have hA := C.intertwine p q firstBlock (merges_first x hx hx₂) firstLabel
  have hB := C.intertwine p halfRow halfBlock (merges_half x hx hx₂) firstLabel
  rw [C.half_swap] at hB
  have h := C.lossless p (firstLabel ∘ halfBlock) (firstLabel ∘ firstBlock)
  rw [hB, hA] at h
  have h' : (1 / 2 : ℂ) * C.coin q firstLabel 1 = (x : ℂ) := by
    simpa [weightedInner, Fin.sum_univ_three, p, testRow, firstLabel,
      halfBlock, firstBlock, flip, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] using h
  linear_combination 2 * h'

private theorem binaryFirst_small (x : ℝ) (hx : 0 < x) (hx₂ : x < 1 / 2) :
    C.coin (binary x hx (by linarith)) firstLabel =
      fun i => 2 * (x : ℂ) - firstLabel i := by
  let q := binary x hx (by linarith)
  have hb := C.binaryOutside_small x hx hx₂
  have h := C.lossless q 1 firstLabel
  rw [C.coin_one] at h
  have hm : (x : ℂ) * C.coin q firstLabel 0 +
      (1 - (x : ℂ)) * C.coin q firstLabel 1 = (x : ℂ) := by
    simpa [weightedInner, Fin.sum_univ_two, q, binary, firstLabel] using h
  have ha : C.coin q firstLabel 0 = 2 * (x : ℂ) - 1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne')
    linear_combination hm - (1 - (x : ℂ)) * hb
  funext i
  fin_cases i
  · exact ha
  · simpa [firstLabel] using hb

private theorem merges_flip (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
    Merges (binary x hx hx₁) (binary (1 - x) (by linarith) (by linarith)) flip := by
  intro j
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> simp [binary, flip]

private theorem firstLabel_compl : 1 - firstLabel = firstLabel ∘ flip := by
  funext i
  fin_cases i <;> simp [firstLabel, flip]

/-- The binary indicator coefficients are fixed at every positive pair of
weights. The large-weight case follows from the smaller complement. -/
theorem binaryFirst (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
    C.coin (binary x hx hx₁) firstLabel = fun i => 2 * (x : ℂ) - firstLabel i := by
  rcases lt_trichotomy x (1 / 2) with h | rfl | h
  · exact C.binaryFirst_small x hx h
  · change C.coin halfRow firstLabel = _
    rw [C.half_swap]
    funext i
    fin_cases i <;> norm_num [firstLabel, flip]
  · let q := binary x hx hx₁
    have hnat := C.intertwine q _ flip (merges_flip x hx hx₁) firstLabel
    rw [C.binaryFirst_small (1 - x) (by linarith) (by linarith)] at hnat
    have hc := (C.coin q).map_sub 1 firstLabel
    rw [firstLabel_compl, C.coin_one, hnat] at hc
    funext i
    have hi := congrFun hc i
    simp only [Function.comp_apply, Pi.sub_apply, Pi.one_apply, Complex.ofReal_sub,
      Complex.ofReal_one] at hi
    have hcompl := congrFun firstLabel_compl i
    change 1 - firstLabel i = firstLabel (flip i) at hcompl
    linear_combination hi - hcompl

private theorem merges_label {α : Type} [Fintype α] [DecidableEq α]
    (p : Row α) (j : α) (hj : p.weight j < 1) :
    Merges p (binary (p.weight j) (p.pos j) hj) (fun i => if i = j then (0 : Fin 2) else 1) := by
  intro k
  have hsum := Finset.sum_erase_add Finset.univ p.weight (Finset.mem_univ j)
  rw [p.total] at hsum
  fin_cases k
  · simp [binary, Finset.sum_filter]
  · have hfilter :
        (Finset.univ.filter (fun i : α => (if i = j then 0 else 1 : Fin 2) = 1)) =
          Finset.univ.erase j := by
      ext i
      by_cases h : i = j <;> simp [h]
    change 1 - p.weight j =
      ∑ i ∈ Finset.univ.filter (fun i : α => (if i = j then 0 else 1 : Fin 2) = 1), p.weight i
    rw [hfilter]
    linarith

def indicator {α : Type} [DecidableEq α] (j i : α) : ℂ := if i = j then 1 else 0

/-- The column for a single fine label follows by merging its complement.
The one-label row is already fixed by the constant-function theorem. -/
theorem coin_column {α : Type} [Fintype α] [DecidableEq α]
    (p : Row α) (j i : α) :
    C.coin p (indicator j) i = 2 * (p.weight j : ℂ) - indicator j i := by
  by_cases h : ∃ k : α, k ≠ j
  · obtain ⟨k, hk⟩ := h
    have hj : p.weight j < 1 := by
      rw [← p.total]
      exact Finset.single_lt_sum hk (Finset.mem_univ j) (Finset.mem_univ k) (p.pos k)
        (fun m _ _ => (p.pos m).le)
    let π : α → Fin 2 := fun k => if k = j then 0 else 1
    have he : firstLabel ∘ π = indicator j := by
      funext k
      by_cases hk' : k = j <;> simp [π, firstLabel, indicator, hk']
    have hc := C.intertwine p _ π (merges_label p j hj) firstLabel
    rw [he, C.binaryFirst] at hc
    simpa only [Function.comp_apply, ← congrFun he i] using congrFun hc i
  · have hall (k : α) : k = j := not_not.mp (fun hk => h ⟨k, hk⟩)
    have hweight : p.weight j = 1 := by
      rw [← p.total]
      symm
      exact Finset.sum_eq_single j (fun k _ hk => (hk (hall k)).elim)
        (fun hn => (hn (Finset.mem_univ j)).elim)
    have he : indicator j = (1 : α → ℂ) := by
      funext k
      simp [indicator, hall k]
    rw [he, C.coin_one, hweight]
    norm_num

/-- Every such port rule is the reflection in the constant function. -/
theorem coin_eq_reflection {α : Type} [Fintype α] (p : Row α) (f : α → ℂ) (i : α) :
    C.coin p f i = 2 * mean p f - f i := by
  classical
  have hs : (∑ j, f j • indicator j) = f := by
    funext k
    simp [Finset.sum_apply, indicator, smul_eq_mul, mul_ite, Finset.sum_ite_eq]
  have h := congrFun (map_sum (C.coin p) (fun j => f j • indicator j) Finset.univ) i
  rw [hs, Finset.sum_apply] at h
  rw [h]
  simp_rw [LinearMap.map_smul, Pi.smul_apply, C.coin_column, smul_eq_mul, mul_sub]
  rw [Finset.sum_sub_distrib]
  unfold mean
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · simp [indicator, mul_ite, Finset.sum_ite_eq]

/-- Reflection in the constant function for a row with its original weights. -/
def reflectionCoin {α : Type} [Fintype α] (p : Row α) : (α → ℂ) →ₗ[ℂ] (α → ℂ) where
  toFun f i := 2 * mean p f - f i
  map_add' f g := by
    have h : mean p (f + g) = mean p f + mean p g := by
      simp [mean, mul_add, Finset.sum_add_distrib]
    funext i
    simp only [h, Pi.add_apply]
    ring
  map_smul' a f := by
    have h : mean p (a • f) = a * mean p f := by
      unfold mean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    funext i
    simp only [h, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem reflection_lossless {α : Type} [Fintype α] (p : Row α) (f g : α → ℂ) :
    weightedInner p (reflectionCoin p f) (reflectionCoin p g) = weightedInner p f g := by
  have htotal : (∑ i, (p.weight i : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, p.total, Complex.ofReal_one]
  have hconj : (∑ i, (p.weight i : ℂ) * conj (f i)) = conj (mean p f) := by
    simp [mean, map_sum, map_mul]
  calc
    _ = (∑ i, (4 * conj (mean p f) * mean p g) * (p.weight i : ℂ)) -
        (∑ i, (2 * conj (mean p f)) * ((p.weight i : ℂ) * g i)) -
        (∑ i, (2 * mean p g) * ((p.weight i : ℂ) * conj (f i))) + weightedInner p f g := by
      unfold weightedInner
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [reflectionCoin, map_ofNat]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, htotal, hconj]
      change 4 * conj (mean p f) * mean p g * 1 -
        (2 * conj (mean p f)) * mean p g -
        (2 * mean p g) * conj (mean p f) + weightedInner p f g = weightedInner p f g
      ring

private theorem mean_pullback {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (p : Row α) (q : Row β) (π : α → β) (hpq : Merges p q π) (f : β → ℂ) :
    mean p (f ∘ π) = mean q f := by
  unfold mean
  calc
    _ = ∑ j : β, ∑ i ∈ Finset.univ.filter (fun i => π i = j), (p.weight i : ℂ) * f (π i) :=
      (Finset.sum_fiberwise Finset.univ π (fun i => (p.weight i : ℂ) * f (π i))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ i ∈ Finset.univ.filter (fun i => π i = j), (p.weight i : ℂ) * f j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← hpq j]

/-- The reflection family realizes all of the hypotheses of the rigidity
theorem for every positive normalized finite row. -/
def canonical : Family where
  coin p := reflectionCoin p
  lossless := reflection_lossless
  intertwine p q π h f := by
    funext i
    change 2 * mean p (f ∘ π) - f (π i) = 2 * mean q f - f (π i)
    rw [mean_pullback p q π h]
  half_swap f := by
    have h : 2 * mean halfRow f = f 0 + f 1 := by
      norm_num [mean, halfRow, binary, Fin.sum_univ_two]
      ring
    funext i
    change 2 * mean halfRow f - f i = f (flip i)
    rw [h]
    fin_cases i <;> simp [flip]

theorem coin_eq_canonical {α : Type} [Fintype α] (p : Row α) :
    C.coin p = canonical.coin p := by
  apply LinearMap.ext
  intro f
  funext i
  exact C.coin_eq_reflection p f i

end Family
end
end PortRefinementRigidity
