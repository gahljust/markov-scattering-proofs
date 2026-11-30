import MarkovScattering.InteractionSymmetryReadout

/-! Reconstruction for any finite rooted chain with the tested triangle
covariance, rather than only the canonical representative. -/

namespace MarkovScattering.InteractionSymmetry
open FiniteReturn
open scoped BigOperators

private theorem hitWithin_congr_kernel {X : Type*} [Fintype X] [DecidableEq X]
    {M N : RootedChain X} (h : M.P = N.P) (B : Finset X)
    (n : ℕ) (x : X) (b : B) : M.hitWithin B n x b = N.hitWithin B n x b := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [RootedChain.hitWithin, RootedChain.hitWithin]
    simp only [h, ih]

private theorem traceKernel_congr_kernel {X : Type*} [Fintype X] [DecidableEq X]
    {M N : RootedChain X} (h : M.P = N.P) (B : Finset X) (a b : B) :
    M.traceKernel B a b = N.traceKernel B a b := by
  unfold RootedChain.traceKernel RootedChain.hitting
  simp only [h, hitWithin_congr_kernel h]

private theorem actual_mixing_pos (M : RootedChain (Fin 3)) (hM : siteCovariant M.P) :
    0 < M.P 0 1 := by
  have hP := siteKernel_classify M.P hM M.rowSum
  have hn := M.nonneg 0 1
  by_contra! h
  have h0 : M.P 0 1 = 0 := le_antisymm h hn
  have hsame : ∀ x y, Relation.ReflTransGen (fun a b => 0 < M.P a b) x y → x = y := by
    intro x y hp
    induction hp with
    | refl => rfl
    | @tail y z hxy hyz ih =>
      have he : y = z := by
        by_contra hne
        rw [hP, h0, siteKernel, if_neg hne] at hyz
        exact (lt_irrefl 0 hyz)
      exact ih.trans he
  have hzero := hsame 0 M.root (M.toRoot 0)
  have hone := hsame 1 M.root (M.toRoot 1)
  exact (by decide : (0 : Fin 3) ≠ 1) (hzero.trans hone.symm)

/-- The exact visible off-diagonal entry on two sites identifies all nine
microscopic transition probabilities for every covariant rooted chain. -/
theorem reconstruct_triangle_kernel (M : RootedChain (Fin 3)) (hM : siteCovariant M.P) :
    M.P = siteKernel (2/3 * M.traceKernel pairWindow firstVisible secondVisible) := by
  have hP := siteKernel_classify M.P hM M.rowSum
  have hr := actual_mixing_pos M hM
  have hb := (siteKernel_stochastic_bounds M.P hM M.rowSum M.nonneg).2
  let N := siteChain (M.P 0 1) hr hb
  have hN : M.P = N.P := hP
  rw [traceKernel_congr_kernel hN pairWindow, ← recover_siteKernel_from_trace]
  exact hN

/-- The same strict window determines the whole standard-channel action. -/
theorem triangle_doublet_from_trace (M : RootedChain (Fin 3)) (hM : siteCovariant M.P)
    (x : Doublet) (i : Fin 3) :
    (∑ j, M.P i j * siteCoordinates x j) =
      (1-2 * M.traceKernel pairWindow firstVisible secondVisible) * siteCoordinates x i := by
  have h := siteKernel_doublet_eigenvalue
    (2/3 * M.traceKernel pairWindow firstVisible secondVisible) x i
  rw [reconstruct_triangle_kernel M hM]
  rw [h]
  ring

end MarkovScattering.InteractionSymmetry
