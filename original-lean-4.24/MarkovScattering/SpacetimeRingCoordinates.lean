import MarkovScattering.SpacetimeRingHolding
import MarkovScattering.SpacetimeRingWindow

/-!
# Every positive nearest-neighbor ring admits lifted conductances

Edge conductances are built recursively from the actual site odds.
The periodicity of those odds gives a constant multiplicative twist on the
integer lift. This lets the nonuniform trace theorem start with an ordinary
ring chain and a finite visible subset.
-/

namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators
open MarkovScattering.FiniteReturn

private def conductanceFromOdds (odds : ℤ → ℝ) (t : ℤ) : ℝ :=
  match t with
  | .ofNat j => ∏ i ∈ Finset.range (j + 1), odds (i : ℤ)
  | .negSucc j => (∏ i ∈ Finset.range j, odds (-1 - (i : ℤ)))⁻¹

private theorem conductanceFromOdds_pos {odds : ℤ → ℝ} (ho : ∀ t, 0 < odds t) (t : ℤ) :
    0 < conductanceFromOdds odds t := by
  cases t with
  | ofNat j =>
    exact Finset.prod_pos (fun i _ => ho _)
  | negSucc j =>
    exact inv_pos.mpr (Finset.prod_pos (fun i _ => ho _))

private theorem conductanceFromOdds_rec {odds : ℤ → ℝ} (ho : ∀ t, 0 < odds t) (t : ℤ) :
    conductanceFromOdds odds t = odds t * conductanceFromOdds odds (t - 1) := by
  cases t with
  | ofNat j =>
    cases j with
    | zero =>
      change (∏ i ∈ Finset.range 1, odds (i : ℤ)) =
        odds 0 * (∏ i ∈ Finset.range 0, odds (-1 - (i : ℤ)))⁻¹
      simp
    | succ j =>
      change conductanceFromOdds odds ((j + 1 : ℕ) : ℤ) =
        odds ((j + 1 : ℕ) : ℤ) * conductanceFromOdds odds (((j + 1 : ℕ) : ℤ) - 1)
      rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega]
      change (∏ i ∈ Finset.range (j + 1 + 1), odds (i : ℤ)) =
        odds ((j + 1 : ℕ) : ℤ) * ∏ i ∈ Finset.range (j + 1), odds (i : ℤ)
      rw [Finset.prod_range_succ, mul_comm]
  | negSucc j =>
    rw [show Int.negSucc j - 1 = Int.negSucc (j + 1) by
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
      omega]
    change (∏ i ∈ Finset.range j, odds (-1 - (i : ℤ)))⁻¹ =
      odds (Int.negSucc j) * (∏ i ∈ Finset.range (j + 1), odds (-1 - (i : ℤ)))⁻¹
    rw [Finset.prod_range_succ, show -1 - (j : ℤ) = Int.negSucc j by
      rw [Int.negSucc_eq]
      omega, mul_inv, mul_left_comm, mul_inv_cancel₀ (ho _).ne', mul_one]

private theorem conductanceFromOdds_period {odds : ℤ → ℝ} (ho : ∀ t, 0 < odds t)
    {N : ℤ} (hperiod : ∀ t, odds (t + N) = odds t) (t : ℤ) :
    conductanceFromOdds odds (t + N) =
      (conductanceFromOdds odds N / conductanceFromOdds odds 0) * conductanceFromOdds odds t := by
  let c := conductanceFromOdds odds
  let H := c N / c 0
  have hstep (u : ℤ) :
      c (u + N) = H * c u ↔ c (u - 1 + N) = H * c (u - 1) := by
    change conductanceFromOdds odds (u + N) =
      H * conductanceFromOdds odds u ↔ _
    rw [conductanceFromOdds_rec ho (u + N), conductanceFromOdds_rec ho u, hperiod,
      show u + N - 1 = u - 1 + N by omega]
    change odds u * c (u - 1 + N) = H * (odds u * c (u - 1)) ↔ _
    rw [mul_left_comm H, mul_right_inj' (ho u).ne']
  change c (t + N) = H * c t
  refine Int.inductionOn' (motive := fun t => c (t + N) = H * c t) t 0 ?_ ?_ ?_
  · change c (0 + N) = H * c 0
    rw [zero_add]
    exact (div_mul_cancel₀ _ (conductanceFromOdds_pos ho 0).ne').symm
  · intro k hk ih
    apply (hstep (k + 1)).mpr
    simpa only [add_sub_cancel_right] using ih
  · intro k hk ih
    exact (hstep k).mp ih

private def ringOdds {n : ℕ} (p : ZMod n → ℝ) (t : ℤ) : ℝ :=
  p (t : ZMod n) / (1 - p (t : ZMod n))

private theorem ringOdds_pos {n : ℕ} {p : ZMod n → ℝ}
    (hp : ∀ x, 0 < p x) (hp1 : ∀ x, p x < 1) (t : ℤ) : 0 < ringOdds p t :=
  div_pos (hp _) (sub_pos.mpr (hp1 _))

private theorem ringOdds_period {n : ℕ} (p : ZMod n → ℝ) (t : ℤ) :
    ringOdds p (t + (n : ℤ)) = ringOdds p t := by
  simp only [ringOdds, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

private theorem ringOdds_matches {n : ℕ} {p : ZMod n → ℝ}
    (hp : ∀ x, 0 < p x) (hp1 : ∀ x, p x < 1) (t : ℤ) :
    ringForward (conductanceFromOdds (ringOdds p)) t = p (t : ZMod n) ∧
      ringBackward (conductanceFromOdds (ringOdds p)) t = 1 - p (t : ZMod n) := by
  let odds := ringOdds p
  let c := conductanceFromOdds odds
  have ho := ringOdds_pos hp hp1
  have hc := conductanceFromOdds_pos ho
  have hbalance : c t * (1 - p (t : ZMod n)) = p (t : ZMod n) * c (t - 1) := by
    change conductanceFromOdds odds t * (1 - p (t : ZMod n)) =
      p (t : ZMod n) * conductanceFromOdds odds (t - 1)
    rw [conductanceFromOdds_rec ho t]
    unfold odds ringOdds
    field_simp [(sub_pos.mpr (hp1 (t : ZMod n))).ne']
  have hf : ringForward c t = p (t : ZMod n) := by
    unfold ringForward
    rw [div_eq_iff (add_pos (hc t) (hc (t - 1))).ne']
    linarith only [hbalance]
  have hb : ringBackward c t = 1 - p (t : ZMod n) := by
    linarith only [hf, ringForward_add_backward hc t]
  exact ⟨hf, hb⟩

/-- Assign lifted conductances to any positive ring kernel by its actual odds. -/
def LiftedRing.ofNearest {n : ℕ} [NeZero n] (M : RootedChain (ZMod n))
    (p : ZMod n → ℝ) (hp : ∀ x, 0 < p x) (hp1 : ∀ x, p x < 1)
    (hkernel : ∀ x y, M.P x y =
      (if y = x + 1 then p x else 0) + (if y = x - 1 then 1 - p x else 0)) :
    LiftedRing n := by
  let c := conductanceFromOdds (ringOdds p)
  have ho := ringOdds_pos hp hp1
  refine ⟨M, c, conductanceFromOdds_pos ho, c n / c 0,
    conductanceFromOdds_period ho (ringOdds_period p), ?_⟩
  intro t y
  obtain ⟨hf, hb⟩ := ringOdds_matches hp hp1 t
  change M.P (t : ZMod n) y = (if y = (t + 1 : ℤ) then
    ringForward (conductanceFromOdds (ringOdds p)) t else 0) +
    (if y = (t - 1 : ℤ) then ringBackward (conductanceFromOdds (ringOdds p)) t else 0)
  rw [hkernel, hf, hb, Int.cast_add, Int.cast_sub, Int.cast_one]

/-- The kernel with arbitrary site-dependent positive directional probabilities. -/
def nearestRingKernel {n : ℕ} (p : ZMod n → ℝ) (x y : ZMod n) : ℝ :=
  (if y = x + 1 then p x else 0) + (if y = x - 1 then 1 - p x else 0)

private theorem nearestRingKernel_incoming {n : ℕ} [NeZero n] (p w : ZMod n → ℝ)
    (x : ZMod n) :
    (∑ y : ZMod n, w y * nearestRingKernel p y x) =
      w (x - 1) * p (x - 1) + w (x + 1) * (1 - p (x + 1)) := by
  classical
  have hp (y : ZMod n) : (x = y + 1) = (y = x - 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  have hq (y : ZMod n) : (x = y - 1) = (y = x + 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  simp_rw [nearestRingKernel, hp, hq, mul_add, mul_ite, mul_zero]
  rw [Finset.sum_add_distrib]
  simp

private def ringMass (n : ℕ) (c : ℤ → ℝ) (t : ℤ) : ℝ :=
  (c t + c (t - 1)) * ringResistance c t (t + (n : ℤ))

private theorem ringMass_period {n : ℕ} {c : ℤ → ℝ} {H : ℝ}
    (hp : ∀ t, c (t + (n : ℤ)) = H * c t) (hH : 0 < H) (t : ℤ) :
    ringMass n c (t + (n : ℤ)) = ringMass n c t := by
  unfold ringMass
  rw [show t + (n : ℤ) - 1 = (t - 1) + (n : ℤ) by omega,
    ringResistance_shift hp, hp t, hp (t - 1)]
  field_simp [hH.ne']

private theorem ringMass_balance {n : ℕ} {c : ℤ → ℝ} {H : ℝ} (hn : 0 < n)
    (hc : ∀ t, 0 < c t) (hp : ∀ t, c (t + (n : ℤ)) = H * c t) (t : ℤ) :
    ringMass n c (t - 1) * ringForward c (t - 1) +
      ringMass n c (t + 1) * ringBackward c (t + 1) = ringMass n c t := by
  let D (u : ℤ) := ringResistance c u (u + (n : ℤ))
  have hstep (u : ℤ) : c u * (D (u + 1) - D u) = H⁻¹ - 1 := by
    have hu : u + 1 ≤ u + (n : ℤ) := by omega
    have hleft := ringResistance_add c (show u ≤ u + 1 by omega) hu
    have hright := ringResistance_succ (c := c) hu
    rw [ringResistance_edge] at hleft
    have hd : D (u + 1) - D u = (c (u + (n : ℤ)))⁻¹ - (c u)⁻¹ := by
      unfold D
      rw [show u + 1 + (n : ℤ) = u + (n : ℤ) + 1 by omega]
      linarith only [hleft, hright]
    rw [hd, hp, mul_inv]
    field_simp [(hc u).ne']
  have hf (u : ℤ) : ringMass n c u * ringForward c u = c u * D u := by
    unfold ringMass ringForward D
    field_simp [(add_pos (hc u) (hc (u - 1))).ne']
  have hb (u : ℤ) : ringMass n c u * ringBackward c u = c (u - 1) * D u := by
    unfold ringMass ringBackward D
    field_simp [(add_pos (hc u) (hc (u - 1))).ne']
  rw [hf, hb, add_sub_cancel_right]
  have hprev := hstep (t - 1)
  rw [sub_add_cancel] at hprev
  change c (t - 1) * D (t - 1) + c t * D (t + 1) = (c t + c (t - 1)) * D t
  linear_combination hstep t - hprev

private theorem ringPeriodic_mul {w : ℤ → ℝ} {N : ℤ}
    (hp : ∀ t, w (t + N) = w t) (t k : ℤ) : w (t + k * N) = w t := by
  refine Int.inductionOn' (motive := fun k => w (t + k * N) = w t) k 0 ?_ ?_ ?_
  · simp
  · intro k hk ih
    rw [show t + (k + 1) * N = t + k * N + N by ring, hp, ih]
  · intro k hk ih
    rw [← hp (t + (k - 1) * N), show t + (k - 1) * N + N = t + k * N by ring, ih]

/-- Every positive nearest-neighbor kernel has explicit strictly positive
stationary weights and reaches the chosen root. -/
def nearestRingRooted {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : ZMod n → ℝ)
    (hp : ∀ x, 0 < p x) (hp1 : ∀ x, p x < 1) : RootedChain (ZMod n) := by
  let c := conductanceFromOdds (ringOdds p)
  let H := c n / c 0
  have hc := conductanceFromOdds_pos (ringOdds_pos hp hp1)
  have hH : 0 < H := div_pos (hc _) (hc _)
  have hperiod : ∀ t, c (t + (n : ℤ)) = H * c t :=
    conductanceFromOdds_period (ringOdds_pos hp hp1) (ringOdds_period p)
  let w := ringMass n c
  let mass (x : ZMod n) := w (x.val : ℤ)
  have hmass (t : ℤ) : mass (t : ZMod n) = w t := by
    let u : ℤ := ((t : ZMod n).val : ℤ)
    have hcast : (u : ZMod n) = (t : ZMod n) := by
      simp [u]
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u t n).mp hcast
    have htu : t = u + q * (n : ℤ) := by
      rw [mul_comm] at hq
      linarith only [hq]
    change w u = w t
    calc
      _ = w (u + q * (n : ℤ)) := (ringPeriodic_mul (ringMass_period hperiod hH) u q).symm
      _ = _ := congrArg w htu.symm
  refine ⟨nearestRingKernel p, mass, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold nearestRingKernel
    exact add_nonneg (by split <;> linarith only [hp x]) (by split <;> linarith only [hp1 x])
  · intro x
    classical
    simp [nearestRingKernel, Finset.sum_add_distrib]
  · intro x
    exact mul_pos (add_pos (hc _) (hc _)) (ringResistance_pos hc (by omega))
  · intro x
    rw [nearestRingKernel_incoming]
    let t : ℤ := x.val
    have ht : (t : ZMod n) = x := by simp [t]
    obtain ⟨hp', _⟩ := ringOdds_matches hp hp1 (t - 1)
    obtain ⟨_, hq'⟩ := ringOdds_matches hp hp1 (t + 1)
    have hval := ringMass_balance (show 0 < n by omega) hc hperiod t
    change w (t - 1) * _ + w (t + 1) * _ = w t at hval
    rw [hp', hq', ← hmass (t - 1), ← hmass (t + 1), ← hmass t,
      Int.cast_sub, Int.cast_add, Int.cast_one, ht] at hval
    exact hval
  · have hback (x : ZMod n) : 0 < nearestRingKernel p x (x - 1) := by
      simp [nearestRingKernel, (cycleNeighbors_ne n hn x).symm, sub_pos.mpr (hp1 x)]
    have reach (j : ℕ) : Relation.ReflTransGen (fun x y => 0 < nearestRingKernel p x y)
        (j : ZMod n) 0 := by
      induction j with
      | zero => rw [Nat.cast_zero]
      | succ j ih =>
        apply ih.head
        have e : (j : ZMod n) = ((j + 1 : ℕ) : ZMod n) - 1 := by simp
        rw [e]
        exact hback _
    intro x
    simpa only [ZMod.natCast_zmod_val] using reach x.val

/-- Every finite visible subset with at least three sites has the same actual
jump holonomy as the original positive nearest-neighbor ring. -/
theorem ringTrace_arbitraryWindow_holonomy {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (M : RootedChain (ZMod n)) (p : ZMod n → ℝ) (hp : ∀ x, 0 < p x) (hp1 : ∀ x, p x < 1)
    (hkernel : ∀ x y, M.P x y =
      (if y = x + 1 then p x else 0) + (if y = x - 1 then 1 - p x else 0))
    (B : Finset (ZMod n)) (hB : 3 ≤ B.card) :
    ∃ A : RingMarks n B.card, A.window = B ∧
      (∏ j ∈ Finset.range B.card,
        M.hitting (A.nextWindow (j : ℤ)) (A.site (j : ℤ) : ZMod n) (A.right (by omega) _) /
          M.hitting (A.nextWindow (j : ℤ)) (A.site (j : ℤ) : ZMod n) (A.left (by omega) _)) =
      ∏ j ∈ Finset.range n, M.P ((j : ℤ) : ZMod n) (((j : ℤ) : ZMod n) + 1) /
        M.P ((j : ℤ) : ZMod n) (((j : ℤ) : ZMod n) - 1) := by
  obtain ⟨A, hA⟩ := RingMarks.exists_for_window B (Finset.card_pos.mp (by omega))
  refine ⟨A, hA, ?_⟩
  exact (LiftedRing.ofNearest M p hp hp1 hkernel).jump_holonomy_actual A hn hB

/-- End-to-end holonomy law from site biases and an arbitrary retained set.
The stationary weights and cyclic ordering are constructed internally. -/
theorem nearestRing_arbitraryWindow_holonomy {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (p : ZMod n → ℝ) (hp : ∀ x, 0 < p x) (hp1 : ∀ x, p x < 1)
    (B : Finset (ZMod n)) (hB : 3 ≤ B.card) :
    let M := nearestRingRooted hn p hp hp1
    ∃ A : RingMarks n B.card, A.window = B ∧
      (∏ j ∈ Finset.range B.card,
        M.hitting (A.nextWindow (j : ℤ)) (A.site (j : ℤ) : ZMod n) (A.right (by omega) _) /
          M.hitting (A.nextWindow (j : ℤ)) (A.site (j : ℤ) : ZMod n) (A.left (by omega) _)) =
      ∏ j ∈ Finset.range n, p (((j : ℤ) : ZMod n)) / (1 - p (((j : ℤ) : ZMod n))) := by
  dsimp only
  let M := nearestRingRooted hn p hp hp1
  have hkernel (x y : ZMod n) : M.P x y =
      (if y = x + 1 then p x else 0) + (if y = x - 1 then 1 - p x else 0) := rfl
  obtain ⟨A, hA, h⟩ := ringTrace_arbitraryWindow_holonomy hn M p hp hp1 hkernel B hB
  refine ⟨A, hA, h.trans ?_⟩
  apply Finset.prod_congr rfl
  intro j hj
  have hh := cycleNeighbors_ne n hn (((j : ℤ) : ZMod n))
  simp only [hkernel, if_true, if_neg hh, if_neg hh.symm, zero_add, add_zero]

end

end MarkovScattering.Spacetime
