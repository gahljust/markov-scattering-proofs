import MarkovScattering.GraphMomentumSpanningCriterion

/-! Distinct spanning certificates give compatible affine coordinates
on the same momentum fiber. A change of tree preserves the vertex
injections and translates the induced additive change of loop basis. -/

namespace MarkovScattering.GraphMomentum.EmbeddedTree

open EdgeJobs

variable {n : ℕ} {E K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup K]
  {G : Network (n+1) E} (T U : EmbeddedTree G n)

noncomputable def changeOfTree :
    (balancedInjections (Fin (n+1)) K × (T.Chord → K)) ≃+
      (balancedInjections (Fin (n+1)) K × (U.Chord → K)) :=
  T.splitting.symm.trans U.splitting

/-- Re-expressing a flow never changes its supplied vertex injections. -/
theorem changeOfTree_balance (x : balancedInjections (Fin (n+1)) K) (r : T.Chord → K) :
    (T.changeOfTree U (x,r)).1 = x := by
  apply Subtype.ext
  exact T.restore_divergence x.1 x.2 r

/-- On the homogeneous momentum fiber, the change of loop coordinates
is an additive equivalence for any abelian coefficient group. -/
noncomputable def changeOfLoopBasis : (T.Chord → K) ≃+ (U.Chord → K) where
  toFun r := (T.changeOfTree U (0,r)).2
  invFun s := (U.changeOfTree T (0,s)).2
  left_inv r := by
    have he : (0,(T.changeOfTree U (0,r)).2) = T.changeOfTree U (0,r) :=
      Prod.ext (T.changeOfTree_balance U 0 r).symm rfl
    dsimp only
    rw [he]
    exact congrArg Prod.snd ((T.changeOfTree U).symm_apply_apply (0,r))
  right_inv s := by
    have he : (0,(U.changeOfTree T (0,s)).2) = U.changeOfTree T (0,s) :=
      Prod.ext (U.changeOfTree_balance T 0 s).symm rfl
    dsimp only
    rw [he]
    exact congrArg Prod.snd ((U.changeOfTree T).symm_apply_apply (0,s))
  map_add' a b := by
    have he := congrArg Prod.snd ((T.changeOfTree U).map_add (0,a) (0,b))
    simpa only [Prod.mk_add_mk, zero_add] using he

/-- On a nonzero balanced fiber the same linear change is accompanied
by an injection-dependent translation. -/
theorem affine_loop_change (x : balancedInjections (Fin (n+1)) K) (r : T.Chord → K) :
    (T.changeOfTree U (x,r)).2 =
      (T.changeOfTree U (x,0)).2 + T.changeOfLoopBasis U r := by
  have h := congrArg Prod.snd ((T.changeOfTree U).map_add (x,0) (0,r))
  simpa only [Prod.mk_add_mk, add_zero, zero_add, changeOfLoopBasis,
    AddEquiv.coe_mk, Equiv.coe_fn_mk] using h

/-- The loop-only sum for any joint integrand is independent of the
spanning certificate used to eliminate conservation constraints. -/
theorem loop_sum_tree_independent [Fintype K] [DecidableEq K]
    (x : Fin (n+1) → K) (hx : ∑ v, x v = 0) (F : (E → K) → ℂ) :
    (∑ r : T.Chord → K, F (T.restoreFlow x r)) =
      ∑ r : U.Chord → K, F (U.restoreFlow x r) :=
  (T.constrained_sum_by_chords x hx F).symm.trans (U.constrained_sum_by_chords x hx F)

end MarkovScattering.GraphMomentum.EmbeddedTree
