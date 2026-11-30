import MarkovScattering.TraceTower
import Mathlib.Algebra.BigOperators.Field

/-! An observer records a label and may have a distribution of beliefs about
the underlying state. Strong lumpability characterizes when all such beliefs
at that label predict the same future labels. -/

namespace MarkovScattering.Observation
variable {X O : Type*} [Fintype X] [DecidableEq O]
noncomputable section

def next (P : X → X → ℝ) (tag : X → O) (x : X) (b : O) : ℝ :=
  ∑ y, P x y * (if tag y = b then 1 else 0)

def lumpable (P : X → X → ℝ) (tag : X → O) : Prop :=
  ∀ x y, tag x = tag y → ∀ b, next P tag x b = next P tag y b

def supported (tag : X → O) (a : O) (p : X → ℝ) : Prop := ∀ x, tag x ≠ a → p x = 0

def predict (p : X → ℝ) (P : X → X → ℝ) (tag : X → O) (b : O) : ℝ := ∑ x, p x * next P tag x b

def evidence (p : X → ℝ) (tag : X → O) (a : O) : ℝ := ∑ x, if tag x = a then p x else 0

def posterior (p : X → ℝ) (tag : X → O) (a : O) (x : X) : ℝ :=
  (if tag x = a then p x else 0) / evidence p tag a

theorem posterior_is_belief (p : X → ℝ) (tag : X → O) (a : O) (hp : ∀ x, 0 ≤ p x) (ha : 0 < evidence p tag a) :
    (∀ x, 0 ≤ posterior p tag a x) ∧ (∑ x, posterior p tag a x) = 1 ∧ supported tag a (posterior p tag a) := by
  refine ⟨fun x => div_nonneg (by split; exact hp x; exact le_rfl) ha.le, ?_, ?_⟩
  · simp only [posterior, ← Finset.sum_div]
    exact div_self ha.ne'
  · intro x hx
    simp [posterior,hx]

private theorem predict_of_lumpable (P : X → X → ℝ) (tag : X → O) (hl : lumpable P tag)
    (p : X → ℝ) (x : X) (b : O) (hp : (∑ z, p z) = 1) (hs : supported tag (tag x) p) :
    predict p P tag b = next P tag x b := by
  calc
    _ = ∑ z, p z * next P tag x b := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : tag z = tag x
      · rw [hl z x h b]
      · rw [hs z h, zero_mul, zero_mul]
    _ = _ := by rw [← Finset.sum_mul, hp, one_mul]

/-- Exactly when a present label gives an unambiguous forecast for every
normalized nonnegative belief supported on that label. -/
theorem lumpable_iff_belief_agreement (P : X → X → ℝ) (tag : X → O) :
    lumpable P tag ↔
      ∀ (a b : O) (p q : X → ℝ), (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
        (∑ x, p x) = 1 → (∑ x, q x) = 1 → supported tag a p → supported tag a q →
        predict p P tag b = predict q P tag b := by
  classical
  constructor
  · intro h a b p q _ _ hp hq sp sq
    have witness : ∃ x, tag x = a := by
      by_contra! h
      simp [fun x => sp x (h x)] at hp
    obtain ⟨x,rfl⟩ := witness
    rw [predict_of_lumpable P tag h p x b hp sp, predict_of_lumpable P tag h q x b hq sq]
  · intro h x y hxy b
    let δ (z w : X) : ℝ := if z = w then 1 else 0
    have pos (z w : X) : 0 ≤ δ z w := by dsimp only [δ]; split <;> norm_num
    have total (z : X) : (∑ w, δ z w) = 1 := by simp [δ]
    have sup (z : X) : supported tag (tag z) (δ z) := by
      intro w hw; simp [δ, show z ≠ w from fun e => hw (e ▸ rfl)]
    have he := h (tag x) b (δ x) (δ y) (pos x) (pos y) (total x) (total y) (sup x) (hxy ▸ sup y)
    simpa [predict,δ,ite_mul] using he

/-- Ordered observations at every step, starting before the first label. -/
def likelihood (P : X → X → ℝ) (tag : X → O) : List O → X → ℝ
  | [], _ => 1
  | b :: tail, x => ∑ y, P x y * (if tag y = b then likelihood P tag tail y else 0)

theorem lumpable_iff_future_words (P : X → X → ℝ) (tag : X → O) :
    lumpable P tag ↔ ∀ w : List O, ∀ x y, tag x = tag y → likelihood P tag w x = likelihood P tag w y := by
  classical
  constructor
  · intro h w
    induction w with
    | nil => intros; rfl
    | cons b tail ih =>
      intro x y hxy
      by_cases has : ∃ z, tag z = b
      · obtain ⟨z,hz⟩ := has
        have collapse (v : X) : likelihood P tag (b::tail) v = next P tag v b * likelihood P tag tail z := by
          simp only [likelihood, next, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : tag u = b
          · simp [hu, ih u z (hu.trans hz.symm)]
          · simp [hu]
        rw [collapse, collapse, h x y hxy b]
      · push_neg at has
        simp [likelihood,has]
  · intro h x y hxy b
    exact h [b] x y hxy

/-- Lumping on finer labels gives identical probabilities for every coarser
readout at states sharing the finer label. -/
theorem next_coarsening {L : Type*} [DecidableEq L] (P : X → X → ℝ) (tag : X → O)
    (read : O → L) (hl : lumpable P tag) {x y : X} (hxy : tag x = tag y) (l : L) :
    next P (read ∘ tag) x l = next P (read ∘ tag) y l := by
  classical
  let observed := Finset.univ.image tag
  have split (v : X) : next P (read ∘ tag) v l =
      ∑ b ∈ observed, if read b = l then next P tag v b else 0 := by
    unfold next
    calc
      _ = ∑ z, ∑ b ∈ observed, if tag z = b then
          (if read b = l then P v z else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        simp [observed,Function.comp_apply,mul_ite]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : read b = l <;> simp [hb,mul_ite]
  simp only [split,hl x y hxy]

private theorem next_payoff (P : X → X → ℝ) (tag : X → O) (f : X → ℝ)
    (hf : ∀ x y, tag x = tag y → f x = f y) (hl : lumpable P tag) {x y : X} (hxy : tag x = tag y) :
    (∑ z, P x z * f z) = ∑ z, P y z * f z := by
  classical
  let value (b : O) := if h : ∃ z, tag z = b then f h.choose else 0
  have hv (u : X) : value (tag u) = f u := by
    have h : ∃ z, tag z = tag u := ⟨u,rfl⟩
    simp only [value,dif_pos h]
    exact hf _ _ h.choose_spec
  have decompose (v : X) : (∑ z, P v z * f z) =
      ∑ b ∈ Finset.univ.image tag, next P tag v b * value b := by
    unfold next
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    simp [mul_ite, ite_mul, hv]
  rw [decompose,decompose]
  simp only [hl x y hxy]

/-- Agreement on the fine Markov label predicts every later word of coarser
observations, including when the coarser process is itself non-Markovian. -/
theorem coarse_future_words {L : Type*} [DecidableEq L] (P : X → X → ℝ) (tag : X → O)
    (read : O → L) (hl : lumpable P tag) (w : List L) {x y : X} (hxy : tag x = tag y) :
    likelihood P (read ∘ tag) w x = likelihood P (read ∘ tag) w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons b t ih =>
    apply next_payoff P tag _ _ hl hxy
    intro u v h
    simp only [Function.comp_apply,h,ih h]

end
end MarkovScattering.Observation
