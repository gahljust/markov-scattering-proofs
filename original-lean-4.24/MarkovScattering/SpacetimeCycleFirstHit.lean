import MarkovScattering.SpacetimeCycleTrace
import MarkovScattering.TraceKernel

/-!
# First-hit probabilities of the decimated cycle

The visible sites are one residue class modulo the stride k. For a move to a
distinct visible site, the current site is removed from the first-hit window.
The generic finite-chain hitting law then satisfies the cycle Dirichlet
equations on the interval between the two neighboring visible sites.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open MarkovScattering.FiniteReturn

/-- The biased cycle with uniform stationary weights and zero as a reachable root. -/
def cycleRooted (n : ℕ) [NeZero n] (hn : 3 ≤ n) (η : ℝ) : RootedChain (ZMod n) where
  P := cycleKernel n η
  mass := fun _ => 1
  root := 0
  nonneg := (cycleKernel_doublyStochastic n η).1
  rowSum := (cycleKernel_doublyStochastic n η).2.1
  positive := fun _ => zero_lt_one
  stationary := by simpa using (cycleKernel_doublyStochastic n η).2.2
  toRoot := by
    have reach (j : ℕ) :
        Relation.ReflTransGen (fun a b => 0 < cycleKernel n η a b) (j : ZMod n) 0 := by
      induction j with
      | zero => rw [Nat.cast_zero]
      | succ j ih =>
        apply ih.head
        rw [show (j : ZMod n) = ((j + 1 : ℕ) : ZMod n) - 1 by simp]
        rw [(cycleKernel_neighbors n hn η ((j + 1 : ℕ) : ZMod n)).2]
        exact div_pos (Real.exp_pos _) (cycleEnergy_pos η)
    intro x
    simpa only [ZMod.natCast_zmod_val] using reach x.val

/-- The next-distinct-observation window consists of all stride-k sites except x. -/
def cycleNextWindow (m k : ℕ) [NeZero (k * m)] (x : ZMod (k * m)) :
    Finset (ZMod (k * m)) :=
  Finset.univ.filter (fun y =>
    y ≠ x ∧ ZMod.castHom (dvd_mul_right k m) (ZMod k) (y - x) = 0)

private theorem cycleTraceInterval_size {m k : ℕ} (hm : 3 ≤ m) (hk : 0 < k) :
    2 * k < k * m := by
  calc
    2 * k < 3 * k := Nat.mul_lt_mul_of_pos_right (by decide) hk
    _ = k * 3 := Nat.mul_comm _ _
    _ ≤ k * m := Nat.mul_le_mul_left k hm

private theorem cycleNextWindow_mem_interval {m k i : ℕ} [NeZero (k * m)]
    (hm : 3 ≤ m) (hk : 0 < k) (x : ZMod (k * m)) (hi : i ≤ 2 * k) :
    cycleTraceInterval (k * m) k x i ∈ cycleNextWindow m k x ↔ i ≠ k ∧ k ∣ i := by
  have hc : cycleTraceInterval (k * m) k x k = x := by simp [cycleTraceInterval]
  have hne : cycleTraceInterval (k * m) k x i ≠ x ↔ i ≠ k := by
    apply not_congr
    constructor
    · intro h
      apply cycleTraceInterval_injective _ _ (cycleTraceInterval_size hm hk) x hi (by omega)
      exact h.trans hc.symm
    · intro h
      simpa only [h] using hc
  have hzero : (k : ZMod k) = 0 := ZMod.natCast_self k
  have hcast :
      ZMod.castHom (dvd_mul_right k m) (ZMod k) (cycleTraceInterval (k * m) k x i - x) =
        (i : ZMod k) := by
    have hs : cycleTraceInterval (k * m) k x i - x = (i : ZMod (k * m)) - (k : ZMod (k * m)) := by
      unfold cycleTraceInterval
      abel
    rw [hs, map_sub, map_natCast, map_natCast, hzero, sub_zero]
  simp only [cycleNextWindow, Finset.mem_filter, Finset.mem_univ, true_and,
    hne, hcast, ZMod.natCast_eq_zero_iff]

private theorem cycleNextWindow_hidden {m k i : ℕ} [NeZero (k * m)]
    (hm : 3 ≤ m) (hk : 0 < k) (x : ZMod (k * m)) (hi : 0 < i) (hi' : i < 2 * k) :
    cycleTraceInterval (k * m) k x i ∉ cycleNextWindow m k x := by
  rw [cycleNextWindow_mem_interval hm hk x hi'.le]
  rintro ⟨hne, ⟨j, rfl⟩⟩
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have hj2 : j < 2 := by
    by_contra! hj
    have hcontra := Nat.mul_le_mul_left k hj
    omega
  have hj1 : j = 1 := by omega
  simp [hj1] at hne

private theorem cycleTraceInterval_endpoints_ne {m k : ℕ} (hm : 3 ≤ m) (hk : 0 < k)
    (x : ZMod (k * m)) :
    cycleTraceInterval (k * m) k x 0 ≠ cycleTraceInterval (k * m) k x (2 * k) := by
  intro h
  have h0 := cycleTraceInterval_injective (k * m) k (cycleTraceInterval_size hm hk)
    x (i := 0) (j := 2 * k) (by omega) le_rfl h
  omega

theorem cycleNextWindow_endpoints {m k : ℕ} [NeZero (k * m)] (hm : 3 ≤ m) (hk : 0 < k)
    (x : ZMod (k * m)) :
    cycleTraceInterval (k * m) k x 0 ∈ cycleNextWindow m k x ∧
    cycleTraceInterval (k * m) k x (2 * k) ∈ cycleNextWindow m k x := by
  refine ⟨(cycleNextWindow_mem_interval hm hk x (i := 0) (by omega)).mpr
    ⟨by omega, dvd_zero k⟩, (cycleNextWindow_mem_interval hm hk x (i := 2 * k) le_rfl).mpr
    ⟨by omega, dvd_mul_left k 2⟩⟩

/-- Genuine first-hit probabilities of the retained-site observer. For either
neighboring site the odds are those of the biased cycle at rapidity k*eta.
Every other first-hit probability is zero. -/
theorem cycleNextWindow_hitting (m : ℕ) (hm : 3 ≤ m) {k : ℕ} (hk : 0 < k)
    [NeZero (k * m)] (η : ℝ) (x : ZMod (k * m)) (b : cycleNextWindow m k x) :
    (cycleRooted (k * m) (hm.trans (by
      simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk))) η).hitting
        (cycleNextWindow m k x) x b =
      if b.val = cycleTraceInterval (k * m) k x (2 * k) then cycleForward ((k : ℝ) * η)
      else if b.val = cycleTraceInterval (k * m) k x 0 then cycleBackward ((k : ℝ) * η)
      else 0 := by
  let left := cycleTraceInterval (k * m) k x 0
  let right := cycleTraceInterval (k * m) k x (2 * k)
  let rapidity := (k : ℝ) * η
  have hn : 3 ≤ k * m := hm.trans (by
    simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk))
  let M := cycleRooted (k * m) hn η
  let B := cycleNextWindow m k x
  obtain ⟨hleft, hright⟩ := cycleNextWindow_endpoints hm hk x
  have hne : left ≠ right := cycleTraceInterval_endpoints_ne hm hk x
  let g (y : ZMod (k * m)) := M.hitting B y b
  have hmid : g x = g left + (g right - g left) * cycleForward rapidity := by
    apply cycleTrace_harmonic_midpoint m hm hk η x
    intro i hi
    exact M.hitting_hidden B _
      (cycleNextWindow_hidden hm hk x (by omega) hi) b
  change g x = if b.val = right then cycleForward rapidity
    else if b.val = left then cycleBackward rapidity else 0
  rw [hmid, show g left = _ by exact M.hitting_visible B left hleft b,
    show g right = _ by exact M.hitting_visible B right hright b]
  by_cases hr : b.val = right
  · simp [hr, hne]
  · by_cases hl : b.val = left
    · have hb := cycleForward_add_backward rapidity
      simp [hl, hne, Ne.symm hne]
      linarith only [hb]
    · simp [hr, Ne.symm hr, hl, Ne.symm hl]

/-- The log circulation measured from genuine first-hit probabilities is
unchanged by a uniform decimation. -/
theorem cycleNextWindow_preserves_affinity (m : ℕ) (hm : 3 ≤ m) {k : ℕ} (hk : 0 < k)
    [NeZero (k * m)] (η : ℝ) (x : ZMod (k * m)) :
    let B := cycleNextWindow m k x
    let ends := cycleNextWindow_endpoints hm hk x
    let left : B := ⟨cycleTraceInterval (k * m) k x 0, ends.1⟩
    let right : B := ⟨cycleTraceInterval (k * m) k x (2 * k), ends.2⟩
    let M := cycleRooted (k * m)
      (hm.trans (by simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk))) η
    (m : ℝ) * Real.log (M.hitting B x right / M.hitting B x left) =
      cycleLogAffinity (k * m) η x := by
  dsimp only
  rw [cycleNextWindow_hitting m hm hk, cycleNextWindow_hitting m hm hk]
  simp only [if_true, cycleTraceInterval_endpoints_ne hm hk x, if_false]
  have hn : 3 ≤ k * m := hm.trans (by
    simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk))
  letI : NeZero m := ⟨by omega⟩
  have h := cycleLogAffinity_eq m hm ((k : ℝ) * η) (0 : ZMod m)
  obtain ⟨hp, hq⟩ := cycleKernel_neighbors m hm ((k : ℝ) * η) (0 : ZMod m)
  simp only [cycleLogAffinity, hp, hq] at h
  unfold cycleForward cycleBackward
  rw [h, cycleLogAffinity_eq (k * m) hn, Nat.cast_mul]
  ring

end

end MarkovScattering.Spacetime
