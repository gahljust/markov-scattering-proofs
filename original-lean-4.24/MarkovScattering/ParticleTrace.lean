import MarkovScattering.ParticleWalk
import MarkovScattering.TraceKernel
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence

open scoped BigOperators Topology

namespace MarkovScattering.ParticleWalk.Walk

open Filter

variable {X I : Type*} [Fintype X] [Fintype I] (W : Walk X I)

private theorem harmonic_nonpos {A : Set X} {f : X → ℝ}
    (reachesBoundary : ∀ x, ∃ a ∈ A, W.Reaches x a)
    (boundary : ∀ x ∈ A, f x = 0)
    (harmonic : ∀ x ∉ A, ∑ y, W.kernel x y * f y = f x) (x : X) :
    f x ≤ 0 := by
  classical
  obtain ⟨z, _, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨x, Finset.mem_univ _⟩
  have hzmax (a : X) : f a ≤ f z := hmax a (Finset.mem_univ _)
  apply (hzmax x).trans
  by_contra! hpos
  have constantAtMaximum (a b : X) (ha : f a = f z) (hab : 0 < W.kernel a b) :
      f b = f z := by
    have haout : a ∉ A := fun hav => hpos.ne' (ha ▸ boundary a hav)
    have hterms : (∑ y, W.kernel a y * (f z - f y)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, W.kernel_row_sum, one_mul,
        harmonic a haout, ha, sub_self]
    have hb :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        mul_nonneg (W.kernel_nonneg a y) (sub_nonneg.mpr (hzmax y))).1 hterms b (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hab.ne')).symm
  obtain ⟨a, ha, n, hn⟩ := reachesBoundary z
  have hpath : ∀ n a, 0 < W.stepProb n z a → f a = f z := by
    intro n
    induction n with
    | zero =>
      intro a hn
      by_cases h : z = a
      · rw [← h]
      · simp [stepProb, h] at hn
    | succ n ih =>
      intro a hn
      obtain ⟨b, hb, hba⟩ := (W.stepProb_succ_pos_iff n z a).1 hn
      exact constantAtMaximum b a (ih b hb) hba
  exact hpos.ne' ((hpath n a hn) ▸ boundary a ha)

/-- Finite-chain Dirichlet uniqueness when every state can reach the observed set. -/
theorem harmonic_unique {A : Set X} {f g : X → ℝ}
    (reachesBoundary : ∀ x, ∃ a ∈ A, W.Reaches x a)
    (boundary : ∀ x ∈ A, f x = g x)
    (harmonicF : ∀ x ∉ A, ∑ y, W.kernel x y * f y = f x)
    (harmonicG : ∀ x ∉ A, ∑ y, W.kernel x y * g y = g x) :
    f = g := by
  funext x
  have difference_le (f g : X → ℝ)
      (hfg : ∀ x ∈ A, f x = g x)
      (hf : ∀ x ∉ A, ∑ y, W.kernel x y * f y = f x)
      (hg : ∀ x ∉ A, ∑ y, W.kernel x y * g y = g x) :
      f x ≤ g x := by
    apply sub_nonpos.mp
    apply W.harmonic_nonpos reachesBoundary (f := fun y => f y - g y)
    · intro a ha
      exact sub_eq_zero.mpr (hfg a ha)
    · intro a ha
      simp only [mul_sub, Finset.sum_sub_distrib, hf a ha, hg a ha]
  exact le_antisymm (difference_le f g boundary harmonicF harmonicG)
    (difference_le g f (fun a ha => (boundary a ha).symm) harmonicG harmonicF)

/-- An observable is fixed by the kernel exactly when it is constant on
every generated orbit. -/
theorem harmonic_iff_orbit_constant (f : X → ℝ) :
    (∀ x, ∑ y, W.kernel x y * f y = f x) ↔
      ∀ x y, W.Orbit x y → f y = f x := by
  classical
  constructor
  · intro hf x y hxy
    let A : Set X := {a | ¬ W.Orbit x a ∨ a = x}
    let g (a : X) := if W.Orbit x a then f x else f a
    have reachA (z : X) : ∃ a ∈ A, W.Reaches z a := by
      by_cases h : W.Orbit x z
      · exact ⟨x, Or.inr rfl, ((W.communicates_iff_orbit x z).2 h).2⟩
      · exact ⟨z, Or.inl h, W.reaches_self z⟩
    have hboundary (a : X) (ha : a ∈ A) : f a = g a := by
      change ¬ W.Orbit x a ∨ a = x at ha
      rcases ha with h | rfl
      · simp [g, h]
      · simp [g]
    have hharmonic (a : X) (ha : a ∉ A) : ∑ b, W.kernel a b * g b = g a := by
      have hxa : W.Orbit x a := by
        by_contra! h
        exact ha (Or.inl h)
      have hconst (b : X) : W.kernel a b * g b = W.kernel a b * f x := by
        by_cases hb : W.Orbit x b
        · simp [g, hb]
        · rw [W.kernel_zero_of_not_orbit hxa hb, zero_mul, zero_mul]
      simp only [hconst, ← Finset.sum_mul, W.kernel_row_sum, one_mul, g, if_pos hxa]
    have heq := W.harmonic_unique reachA hboundary (fun a _ => hf a) hharmonic
    simpa [g, hxy] using congrFun heq y
  · intro h x
    have hconst (y : X) : W.kernel x y * f y = W.kernel x y * f x := by
      by_cases hxy : W.Orbit x y
      · rw [h x y hxy]
      · have hxx := W.orbit_of_reaches (W.reaches_self x)
        simp only [W.kernel_zero_of_not_orbit hxx hxy, zero_mul]
    simp only [hconst, ← Finset.sum_mul, W.kernel_row_sum, one_mul]

/-- Symmetry makes stationary densities and harmonic observables obey
the same equation, so every stationary law is constant within each orbit. -/
theorem stationary_iff_orbit_constant (density : X → ℝ) :
    (∀ y, ∑ x, density x * W.kernel x y = density y) ↔
      ∀ x y, W.Orbit x y → density y = density x := by
  have h (y : X) :
      ∑ x, density x * W.kernel x y = ∑ x, W.kernel y x * density x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [W.kernel_symm x y, mul_comm]
  simp only [h]
  exact W.harmonic_iff_orbit_constant density

/-- Equivalently, a conserved observable is fixed under each active reflection. -/
theorem harmonic_iff_generators_fixed (f : X → ℝ) :
    (∀ x, ∑ y, W.kernel x y * f y = f x) ↔
      ∀ i, 0 < W.rate i → ∀ x, f (W.reflection i x) = f x := by
  rw [W.harmonic_iff_orbit_constant f]
  constructor
  · intro constant i active x
    exact constant x (W.reflection i x)
      ⟨W.reflection i, Subgroup.subset_closure ⟨i, active, rfl⟩, rfl⟩
  · intro fixed x y orbit
    exact (W.reaches_preserves f fixed (W.reaches_of_orbit orbit)).symm

section Cartesian

variable {D : Type*} [Fintype D]

def dot (v w : D → ℝ) : ℝ := ∑ d, v d * w d

omit [Fintype X] in
theorem dot_reflection (coords : X → D → ℝ) (root : I → D → ℝ)
    (reflection_formula : ∀ i x d, coords (W.reflection i x) d =
      coords x d - dot (root i) (coords x) * root i d)
    (v : D → ℝ) (i : I) (x : X) :
    dot v (coords (W.reflection i x)) =
      dot v (coords x) - dot (root i) (coords x) * dot v (root i) := by
  calc
    _ = ∑ d, (v d * coords x d - dot (root i) (coords x) * (v d * root i d)) := by
      change (∑ d, v d * coords (W.reflection i x) d) = _
      apply Finset.sum_congr rfl
      intro d _
      rw [reflection_formula]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl

/-- For a norm-two reflection realized in Cartesian coordinates, the conserved
linear charges are exactly the orthogonal complement of the active roots.
The movement witness excludes roots acting trivially on the chosen carrier. -/
theorem harmonic_linear_iff_orthogonal (coords : X → D → ℝ) (root : I → D → ℝ)
    (reflection_formula : ∀ i x d, coords (W.reflection i x) d =
      coords x d - dot (root i) (coords x) * root i d)
    (moves : ∀ i, 0 < W.rate i → ∃ x, dot (root i) (coords x) ≠ 0)
    (v : D → ℝ) :
    (∀ x, ∑ y, W.kernel x y * dot v (coords y) = dot v (coords x)) ↔
      ∀ i, 0 < W.rate i → dot v (root i) = 0 := by
  have linear_formula := W.dot_reflection coords root reflection_formula v
  rw [W.harmonic_iff_generators_fixed (fun x => dot v (coords x))]
  constructor
  · intro fixed i active
    obtain ⟨x, hx⟩ := moves i active
    have h := fixed i active x
    rw [linear_formula] at h
    exact (mul_eq_zero.mp (sub_eq_self.mp h)).resolve_left hx
  · intro orthogonal i active x
    rw [linear_formula, orthogonal i active, mul_zero, sub_zero]

omit [Fintype X] in
/-- The moving edges inside a real observer's charge level are precisely
updates by the positive-rate roots orthogonal to the observer's axis. -/
theorem positive_on_level_iff_orthogonal_update
    (coords : X → D → ℝ) (root : I → D → ℝ)
    (embedded : Function.Injective coords)
    (reflection_formula : ∀ i x d, coords (W.reflection i x) d =
      coords x d - dot (root i) (coords x) * root i d)
    (v : D → ℝ) {x y : X} (different : x ≠ y) :
    (0 < W.kernel x y ∧ dot v (coords x) = dot v (coords y)) ↔
      ∃ i, 0 < W.rate i ∧ dot v (root i) = 0 ∧ W.reflection i x = y := by
  constructor
  · rintro ⟨step, level⟩
    obtain ⟨i, active, reflected⟩ := (W.kernel_pos_iff x y).1 step
    have moves : dot (root i) (coords x) ≠ 0 := by
      intro hf
      apply different
      apply embedded
      funext d
      have h := reflection_formula i x d
      rw [reflected, hf, zero_mul, sub_zero] at h
      exact h.symm
    have h := W.dot_reflection coords root reflection_formula v i x
    rw [reflected, ← level] at h
    exact ⟨i, active, (mul_eq_zero.mp (sub_eq_self.mp h.symm)).resolve_left moves, reflected⟩
  · rintro ⟨i, active, orthogonal, reflected⟩
    refine ⟨(W.kernel_pos_iff x y).2 ⟨i, active, reflected⟩, ?_⟩
    have h := W.dot_reflection coords root reflection_formula v i x
    rw [reflected, orthogonal, mul_zero, sub_zero] at h
    exact h.symm

end Cartesian

/-- Expected boundary reward on first hitting the observed set by time (n).
There is no reward if the chain has yet to reach the observed set. -/
noncomputable def hitBy (W : Walk X I) (A : Set X) (reward : X → ℝ) : ℕ → X → ℝ
  | 0, x => by classical exact if x ∈ A then reward x else 0
  | n + 1, x => by
    classical
    exact if x ∈ A then reward x else ∑ y, W.kernel x y * hitBy W A reward n y

private theorem hitBy_unit_interval (A : Set X) (reward : X → ℝ)
    (hr : ∀ x ∈ A, 0 ≤ reward x ∧ reward x ≤ 1) (n : ℕ) (x : X) :
    0 ≤ W.hitBy A reward n x ∧ W.hitBy A reward n x ≤ 1 := by
  classical
  induction n generalizing x with
  | zero =>
    by_cases hx : x ∈ A
    · simpa [hitBy, hx] using hr x hx
    · simp [hitBy, hx, zero_le_one]
  | succ n ih =>
    by_cases hx : x ∈ A
    · simpa [hitBy, hx] using hr x hx
    · simp only [hitBy, if_neg hx]
      refine ⟨Finset.sum_nonneg (fun y _ => mul_nonneg (W.kernel_nonneg x y) (ih y).1), ?_⟩
      calc
        _ ≤ ∑ y, W.kernel x y := by
          refine Finset.sum_le_sum fun y _ => ?_
          simpa using mul_le_mul_of_nonneg_left (ih y).2 (W.kernel_nonneg x y)
        _ = 1 := W.kernel_row_sum x

private theorem hitBy_monotone (A : Set X) (reward : X → ℝ)
    (hr : ∀ x ∈ A, 0 ≤ reward x ∧ reward x ≤ 1) (x : X) :
    Monotone fun n => W.hitBy A reward n x := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero =>
    by_cases hx : x ∈ A
    · simp [hitBy, hx]
    · simpa only [hitBy, if_neg hx] using (W.hitBy_unit_interval A reward hr 1 x).1
  | succ n ih =>
    by_cases hx : x ∈ A
    · simp [hitBy, hx]
    · simp only [hitBy, if_neg hx]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (W.kernel_nonneg x y)

/-- Expected boundary reward on the first hit, obtained by taking all finite
time horizons. Indicator rewards yield first-hit probabilities. -/
noncomputable def firstHit (A : Set X) (reward : X → ℝ) (x : X) : ℝ :=
  ⨆ n, W.hitBy A reward n x

theorem firstHit_eq_on {A : Set X} (reward : X → ℝ) {x : X} (hx : x ∈ A) :
    W.firstHit A reward x = reward x := by
  classical
  unfold firstHit
  have h (n : ℕ) : W.hitBy A reward n x = reward x := by
    cases n <;> simp [hitBy, hx]
  simp [h]

private theorem hitBy_tendsto (A : Set X) (reward : X → ℝ)
    (hr : ∀ x ∈ A, 0 ≤ reward x ∧ reward x ≤ 1) (x : X) :
    Tendsto (fun n => W.hitBy A reward n x) atTop (𝓝 (W.firstHit A reward x)) :=
  tendsto_atTop_ciSup (W.hitBy_monotone A reward hr x)
    ⟨1, by
      rintro value ⟨n, hn⟩
      rw [← hn]
      exact (W.hitBy_unit_interval A reward hr n x).2⟩

theorem firstHit_harmonic {A : Set X} (reward : X → ℝ)
    (hr : ∀ x ∈ A, 0 ≤ reward x ∧ reward x ≤ 1) {x : X} (hx : x ∉ A) :
    ∑ y, W.kernel x y * W.firstHit A reward y = W.firstHit A reward x := by
  classical
  have hsum : Tendsto (fun n => ∑ y, W.kernel x y * W.hitBy A reward n y) atTop
      (𝓝 (∑ y, W.kernel x y * W.firstHit A reward y)) :=
    tendsto_finset_sum (Finset.univ : Finset X) fun y _ =>
      tendsto_const_nhds.mul (W.hitBy_tendsto A reward hr y)
  have hskip := (tendsto_add_atTop_iff_nat 1).2 (W.hitBy_tendsto A reward hr x)
  have heq : (fun n : ℕ => W.hitBy A reward (n + 1) x) =
      fun n => ∑ y, W.kernel x y * W.hitBy A reward n y := by
    funext n
    simp [hitBy, hx]
  rw [← heq] at hsum
  exact tendsto_nhds_unique hsum hskip

/-- On a reachable observed set, the first-hit expectation is the unique
harmonic extension of its boundary rewards. -/
theorem firstHit_eq_of_harmonic {A : Set X} {reward f : X → ℝ}
    (reachesBoundary : ∀ x, ∃ a ∈ A, W.Reaches x a)
    (hr : ∀ x ∈ A, 0 ≤ reward x ∧ reward x ≤ 1)
    (boundary : ∀ x ∈ A, f x = reward x)
    (harmonic : ∀ x ∉ A, ∑ y, W.kernel x y * f y = f x) :
    W.firstHit A reward = f :=
  W.harmonic_unique reachesBoundary
    (fun _ hx => (W.firstHit_eq_on reward hx).trans (boundary _ hx).symm)
    (fun _ hx => W.firstHit_harmonic reward hr hx) harmonic

noncomputable def pointReward (target x : X) : ℝ := by
  classical
  exact if x = target then 1 else 0

/-- For observed states (x,y), take one step from (x) and then wait
for the first visit to the observed set to find the first-return entry. -/
noncomputable def trace (A : Set X) (x y : X) : ℝ := by
  classical
  exact ∑ z, W.kernel x z * W.firstHit A (pointReward y) z

omit [Fintype X] in
private theorem pointReward_unit_interval (target x : X) :
    0 ≤ pointReward target x ∧ pointReward target x ≤ 1 := by
  unfold pointReward
  split <;> simp [zero_le_one]

/-- Every trace row has mass one on an observed set accessible from each state. -/
theorem trace_row_sum (A : Finset X)
    (reachesBoundary : ∀ x, ∃ a ∈ (↑A : Set X), W.Reaches x a) (x : X) :
    ∑ y ∈ A, W.trace (↑A : Set X) x y = 1 := by
  classical
  let f (x : X) := ∑ y ∈ A, W.firstHit (↑A : Set X) (pointReward y) x
  have h_one : f = fun _ => 1 := by
    apply W.harmonic_unique reachesBoundary
    · intro a ha
      simp_rw [f, W.firstHit_eq_on _ ha]
      change a ∈ A at ha
      simp [pointReward, ha]
    · intro a ha
      simp only [f]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [W.firstHit_harmonic _ (fun y _ => pointReward_unit_interval _ y) ha]
    · intro a _
      simp [W.kernel_row_sum]
  unfold trace
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change ∑ z, W.kernel x z * f z = 1
  simp [h_one, W.kernel_row_sum]

theorem reaches_path {x y : X} (h : W.Reaches x y) :
    Relation.ReflTransGen (fun a b => 0 < W.kernel a b) x y := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n generalizing y with
  | zero =>
    by_cases hxy : x = y
    · subst y
      exact Relation.ReflTransGen.refl
    · simp [stepProb, hxy] at hn
  | succ n ih =>
    obtain ⟨z, hz, hy⟩ := (W.stepProb_succ_pos_iff n x y).1 hn
    exact (ih hz).tail hy

/-- The existing rooted finite-chain interface for a reflection walk
with a state accessible from every state. -/
noncomputable def asRootedChain (root : X) (access : ∀ x, W.Reaches x root) :
    FiniteReturn.RootedChain X where
  P := W.kernel
  mass := fun _ => 1
  root := root
  nonneg := W.kernel_nonneg
  rowSum := W.kernel_row_sum
  positive := fun _ => zero_lt_one
  stationary := fun y => by simpa only [one_mul] using W.kernel_col_sum y
  toRoot := fun x => W.reaches_path (access x)

/-- The Dirichlet trace agrees with the project-wide finite-chain trace
whenever the rooted-chain interface applies. -/
theorem trace_eq_rootedChain_trace [DecidableEq X] (root : X) (access : ∀ x, W.Reaches x root)
    (A : Finset X) (hr : root ∈ A) (a b : A) :
    W.trace (↑A : Set X) a b = (W.asRootedChain root access).traceKernel A a b := by
  let M := W.asRootedChain root access
  have hhit : W.firstHit (↑A : Set X) (pointReward b.1) = fun x => M.hitting A x b := by
    apply W.harmonic_unique (A := (↑A : Set X)) (fun x => ⟨root, hr, access x⟩)
    · intro x hx
      rw [W.firstHit_eq_on _ hx, M.hitting_visible A x hx b]
      by_cases he : x = b.1 <;> simp [pointReward, he]
    · exact fun _ hx => W.firstHit_harmonic _ (fun x _ => pointReward_unit_interval _ x) hx
    · intro x hx
      exact (M.hitting_hidden A x hx b).symm
  unfold trace
  rw [hhit]
  rfl

end MarkovScattering.ParticleWalk.Walk
