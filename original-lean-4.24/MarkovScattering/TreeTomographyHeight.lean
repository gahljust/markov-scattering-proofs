import MarkovScattering.TreeTomography
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A uniform stopping bound for comparison of bilinear tree models.
No calibrated basis or nonsingular sample block is required. -/
namespace MarkovScattering.TreeTomography
noncomputable section

variable {A O K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (M : Model A O K V)

def Tree.height : Tree A O → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.height r.height + 1

def Model.level (n : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ t : Tree A O, t.height ≤ n ∧ M.state t = v}

theorem Model.mem_level (n : ℕ) (t : Tree A O) (ht : t.height ≤ n) : M.state t ∈ M.level n :=
  Submodule.subset_span ⟨t,ht,rfl⟩

theorem Model.level_mono : Monotone M.level := by
  intro i j hij
  apply Submodule.span_mono
  rintro v ⟨t,ht,hv⟩
  exact ⟨t,ht.trans hij,hv⟩

private theorem join_level (n : ℕ) (o : O) {x y : V} (hx : x ∈ M.level n) (hy : y ∈ M.level n) :
    M.vertex o x y ∈ M.level (n+1) := by
  apply Submodule.span_induction₂ (p := fun x y _ _ => M.vertex o x y ∈ M.level (n+1)) _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨l,hl,rfl⟩ ⟨r,hr,rfl⟩
    exact M.mem_level _ (.node o l r) (Nat.succ_le_succ (max_le hl hr))
  · intro y _
    simp
  · intro x _
    simp
  · intro x y z _ _ _ hx hy
    simpa only [map_add,LinearMap.add_apply] using (M.level (n+1)).add_mem hx hy
  · intro x y z _ _ _ hy hz
    simpa only [map_add] using (M.level (n+1)).add_mem hy hz
  · intro a v w _ _ hv
    simpa only [map_smul,LinearMap.smul_apply] using (M.level (n+1)).smul_mem a hv
  · intro a v w _ _ hv
    simpa only [map_smul] using (M.level (n+1)).smul_mem a hv

theorem Model.all_states_at_stable_level (n : ℕ) (stable : M.level n = M.level (n+1)) (t : Tree A O) :
    M.state t ∈ M.level n := by
  induction t with
  | leaf a => exact M.mem_level _ (.leaf a) (Nat.zero_le _)
  | node o l r hl hr =>
    rw [stable]
    exact join_level M n o hl hr

theorem Model.all_states_at_dimension [FiniteDimensional K V] (t : Tree A O) :
    M.state t ∈ M.level (Module.finrank K V) := by
  let d := Module.finrank K V
  have exists_stable : ∃ i ≤ d, M.level i = M.level (i+1) := by
    by_contra! h
    have growth (i : ℕ) (bound : i ≤ d+1) : i ≤ Module.finrank K (M.level i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have inc := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (M.level_mono (Nat.le_succ i)) (h i (by omega)))
        exact (Nat.succ_le_succ (ih (by omega))).trans inc
    have contra := (growth (d+1) le_rfl).trans (M.level (d+1)).finrank_le
    exact (Nat.not_succ_le_self d) contra
  obtain ⟨i,hi,he⟩ := exists_stable
  exact M.level_mono hi (M.all_states_at_stable_level i he t)

theorem Model.zero_iff_bounded [FiniteDimensional K V] :
    (∀ t, M.reading t = 0) ↔ ∀ t, t.height ≤ Module.finrank K V → M.reading t = 0 := by
  refine ⟨fun h t _ => h t,?_⟩
  intro h t
  have hk : M.level (Module.finrank K V) ≤ LinearMap.ker M.out := by
    apply Submodule.span_le.mpr
    rintro v ⟨u,hu,rfl⟩
    exact h u hu
  exact hk (M.all_states_at_dimension t)

variable [AddCommGroup W] [Module K W] (N : Model A O K W)

private def difference : Model A O K (V × W) where
  prepare a := (M.prepare a,N.prepare a)
  vertex o := LinearMap.mk₂ K (fun x y : V × W => (M.vertex o x.1 y.1,N.vertex o x.2 y.2))
    (by intros; ext <;> simp) (by intros; ext <;> simp)
    (by intros; ext <;> simp) (by intros; ext <;> simp)
  out := M.out.comp (LinearMap.fst K V W) - N.out.comp (LinearMap.snd K V W)

private theorem difference_state (t : Tree A O) :
    (difference M N).state t = (M.state t,N.state t) := by
  induction t with
  | leaf a => rfl
  | node o l r hl hr =>
    change (difference M N).vertex o ((difference M N).state l) ((difference M N).state r) = _
    rw [hl,hr]
    rfl

/-- Over a finite leaf and interaction alphabet this is a finite
experiment even when the accessible modes and useful probes are unknown.
The number of different trees within the bound can be large. -/
theorem agreements_iff_bounded_height [FiniteDimensional K V] [FiniteDimensional K W] :
    (∀ t, M.reading t = N.reading t) ↔
      ∀ t, t.height ≤ Module.finrank K V + Module.finrank K W → M.reading t = N.reading t := by
  have he (t : Tree A O) : (difference M N).reading t = M.reading t - N.reading t := by
    unfold Model.reading
    rw [difference_state]
    rfl
  simpa only [he,sub_eq_zero,Module.finrank_prod] using (difference M N).zero_iff_bounded

end
end MarkovScattering.TreeTomography
