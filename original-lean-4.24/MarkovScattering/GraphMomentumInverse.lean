import MarkovScattering.GraphMomentum
import MarkovScattering.ZeroOneHull
import Mathlib.Analysis.Convex.StdSimplex

/-! Recognition of a local momentum step from its transition probabilities.
The allowed increments are supplied. When they are distinct, the corresponding
section of the Markov polytope is an actual probability simplex, and its
inverse reads a single row. -/

namespace MarkovScattering.GraphMomentum
noncomputable section
variable {H B : Type*} [Fintype H] [Fintype B] [AddCommGroup B] [DecidableEq B]

def Local (d : H → B) (P : B → B → ℝ) : Prop :=
  (∀ s t, P s t = P 0 (t-s)) ∧ ∀ u, (∀ q, d q ≠ u) → P 0 u = 0

theorem transfer_row (d : H → B) (w : H → ℝ) (s : B) :
    ∑ t, transfer d w s t = ∑ q, w q := by
  unfold transfer
  rw [Finset.sum_comm]
  simp

omit [Fintype B] in
theorem local_transfer (d : H → B) (w : H → ℝ) : Local d (transfer d w) := by
  constructor
  · intro s t
    unfold transfer
    apply Finset.sum_congr rfl
    intro q _
    simp only [zero_add,sub_eq_iff_eq_add,add_comm s]
  · intro u h
    simp [transfer, fun q => (h q).symm]

omit [Fintype B] in
theorem recover_entry {d : H → B} (hd : Function.Injective d) (w : H → ℝ) (q : H) :
    transfer d w 0 (d q) = w q := by
  classical
  simp [transfer,hd.eq_iff]

omit [Fintype B] in
/-- The equations can be tested directly on raw matrix entries. They are
necessary and sufficient, and the increment weights are unique. -/
theorem local_iff_unique {d : H → B} (hd : Function.Injective d) (P : B → B → ℝ) :
    Local d P ↔ ∃! w, transfer d w = P := by
  constructor
  · intro hP
    let w := fun q => P 0 (d q)
    refine ⟨w, ?_, ?_⟩
    · funext s t
      rw [(local_transfer d w).1 s t,hP.1 s t]
      by_cases h : ∃ q, d q = t-s
      · obtain ⟨q,hq⟩ := h
        rw [← hq,recover_entry hd]
      · have hn : ∀ q, d q ≠ t-s := fun q hq => h ⟨q,hq⟩
        rw [(local_transfer d w).2 _ hn,hP.2 _ hn]
    · intro w' h
      funext q
      change w' q = P 0 (d q)
      rw [← h,recover_entry hd]
  · rintro ⟨w,rfl,_⟩
    exact local_transfer d w

omit [Fintype B] in
def transferLinear (d : H → B) : (H → ℝ) →ₗ[ℝ] (B → B → ℝ) where
  toFun := transfer d
  map_add' f g := by
    funext s t
    simp only [transfer,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    split <;> simp
  map_smul' c f := by
    funext s t
    simp only [transfer,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_ite,mul_zero]

/-- A subpolytope described solely by linear equalities between transition
probabilities, inside the ambient row-stochastic polytope. -/
def localSection (d : H → B) : Set (B → B → ℝ) :=
  ZeroOneHull.rowStochastic B B ∩ {P | Local d P}

theorem simplex_image {d : H → B} (hd : Function.Injective d) :
    transferLinear d '' stdSimplex ℝ H = localSection d := by
  ext P
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨⟨?_,?_⟩,local_transfer _ _⟩
    · intro s t
      apply Finset.sum_nonneg
      intro q _
      split <;> first | exact hw.1 _ | exact le_rfl
    · intro s
      exact (transfer_row d w s).trans hw.2
  · rintro ⟨hP,hl⟩
    obtain ⟨w,hw,_⟩ := (local_iff_unique hd P).mp hl
    refine ⟨w,⟨?_,?_⟩,hw⟩
    · intro q
      rw [← recover_entry hd w q,hw]
      exact hP.1 _ _
    · rw [← transfer_row d w 0,hw]
      exact hP.2 _

/-- The vertices used to construct this section are deterministic translations. -/
def shift (u s t : B) : ℝ := if t=s+u then 1 else 0

theorem hull_shifts {d : H → B} (hd : Function.Injective d) :
    convexHull ℝ (Set.range (fun q => shift (d q))) = localSection d := by
  classical
  rw [← simplex_image hd, ← convexHull_basis_eq_stdSimplex ℝ H, LinearMap.image_convexHull,
    ← Set.range_comp]
  congr 2
  funext q s t
  change (if t=s+d q then (1:ℝ) else 0) = ∑ j, if t=s+d j then (if q=j then 1 else 0) else 0
  rw [Finset.sum_eq_single q]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

section Graph
variable {V K : Type*} [DecidableEq V] [AddCommGroup K]

theorem incidence_injective {s t : V} (hst : s ≠ t) :
    Function.Injective (incidence (K := K) s t) := by
  intro a b h
  simpa [incidence,hst] using congrFun h t

/-- A single nonzero momentum transfer identifies both incident vertex
registers, up to exchanging their labels. -/
theorem changed_sites [Fintype V] [DecidableEq K] {s t : V} (hst : s ≠ t) {q : K} (hq : q ≠ 0) :
    Finset.univ.filter (fun v => incidence s t q v ≠ 0) = {s,t} := by
  ext v
  by_cases hs : s=v <;> by_cases ht : t=v <;> simp_all [incidence]
  exact ⟨Ne.symm hs,Ne.symm ht⟩

theorem reverse_incidence (s t : V) (q : K) : incidence t s (-q) = incidence s t q := by
  ext v
  by_cases hs : s=v <;> by_cases ht : t=v <;> simp [incidence,hs,ht]

theorem reversal_same_kernel [DecidableEq K] [Fintype V] [Fintype K]
    (s t : V) (w : K → ℝ) :
    transfer (incidence t s) (fun q => w (-q)) = transfer (incidence s t) w := by
  funext b x
  unfold transfer
  exact Fintype.sum_equiv (Equiv.neg K) _ _ (fun k => by simp [← reverse_incidence s t (-k)])

end Graph
end
end MarkovScattering.GraphMomentum
