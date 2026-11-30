import MarkovScattering.ParticleFamilyProductWalk

/-! Deterministic sensors of one factor of a product reflection walk. The
other factor is hidden even when the whole finite sensor record is retained. -/

namespace MarkovScattering.ParticleFamily

open ParticleWalk
open scoped BigOperators

variable {X Y I J S : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Probability of a specified finite observation record, starting at the
current state. The record includes the label at time zero. -/
noncomputable def historyProbability [DecidableEq S] (W : Walk X I) (sensor : X → S) :
    List S → X → ℝ
  | [], _ => 1
  | a :: as, x =>
    if sensor x = a then ∑ y, W.kernel x y * historyProbability W sensor as y else 0

omit [Fintype X] [Fintype Y] in
theorem product_expect_left (U : Walk X I) (V : Walk Y J) [Fintype X] [Fintype Y]
    (g : X → ℝ) (x : X) (v : Y) :
    ∑ z, (productWalk U V).kernel (x,v) z * g z.1 =
      ((∑ i, U.rate i * g (U.reflection i x)) + (∑ j, V.rate j) * g x) /
        ((∑ i, U.rate i) + ∑ j, V.rate j) := by
  rw [(productWalk U V).kernel_apply_eq_reflection_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_mul]
  rfl

omit [Fintype X] [Fintype Y] in
theorem product_expect_right (U : Walk X I) (V : Walk Y J) [Fintype X] [Fintype Y]
    (g : Y → ℝ) (x : X) (v : Y) :
    ∑ z, (productWalk U V).kernel (x,v) z * g z.2 =
      ((∑ i, U.rate i) * g v + ∑ j, V.rate j * g (V.reflection j v)) /
        ((∑ i, U.rate i) + ∑ j, V.rate j) := by
  rw [(productWalk U V).kernel_apply_eq_reflection_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_mul]
  rfl

/-- No finite matter-only record distinguishes the second coordinates of a
fixed initial matter state, for arbitrary rates of both factors. -/
theorem matter_history_independent [DecidableEq S] (U : Walk X I) (V : Walk Y J)
    (sensor : X → S) (word : List S) (x : X) (u v : Y) :
    historyProbability (productWalk U V) (sensor ∘ Prod.fst) word (x,u) =
      historyProbability (productWalk U V) (sensor ∘ Prod.fst) word (x,v) := by
  induction word generalizing x u v with
  | nil => rfl
  | cons a as ih =>
    let h := historyProbability (productWalk U V) (sensor ∘ Prod.fst) as
    let g : X → ℝ := fun y => h (y,v)
    have hz (z : X × Y) : h z = g z.1 := ih z.1 z.2 v
    have eq (w : Y) :
        ∑ z, (productWalk U V).kernel (x,w) z * h z =
          ∑ z, (productWalk U V).kernel (x,w) z * g z.1 := by
      exact Finset.sum_congr rfl (fun z _ => congrArg (_ * ·) (hz z))
    simp only [historyProbability, Function.comp_apply]
    change (if sensor x = a then ∑ z, (productWalk U V).kernel (x,u) z * h z else 0) =
      if sensor x = a then ∑ z, (productWalk U V).kernel (x,v) z * h z else 0
    rw [eq u, eq v, product_expect_left, product_expect_left]


/-- Dually, a family-only record depends on no initial matter coordinate. -/
theorem family_history_independent [DecidableEq S] (U : Walk X I) (V : Walk Y J)
    (sensor : Y → S) (word : List S) (x y : X) (v : Y) :
    historyProbability (productWalk U V) (sensor ∘ Prod.snd) word (x,v) =
      historyProbability (productWalk U V) (sensor ∘ Prod.snd) word (y,v) := by
  induction word generalizing x y v with
  | nil => rfl
  | cons a as ih =>
    let h := historyProbability (productWalk U V) (sensor ∘ Prod.snd) as
    let g : Y → ℝ := fun w => h (y,w)
    have hz (z : X × Y) : h z = g z.2 := ih z.1 y z.2
    have eq (w : X) :
        ∑ z, (productWalk U V).kernel (w,v) z * h z =
          ∑ z, (productWalk U V).kernel (w,v) z * g z.2 := by
      exact Finset.sum_congr rfl (fun z _ => congrArg (_ * ·) (hz z))
    simp only [historyProbability, Function.comp_apply]
    change (if sensor v = a then ∑ z, (productWalk U V).kernel (x,v) z * h z else 0) =
      if sensor v = a then ∑ z, (productWalk U V).kernel (y,v) z * h z else 0
    rw [eq x, eq y, product_expect_right, product_expect_right]

end MarkovScattering.ParticleFamily
