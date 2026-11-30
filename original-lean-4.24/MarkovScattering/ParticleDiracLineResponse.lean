import MarkovScattering.ParticleDiracLineSource
import MarkovScattering.Orderings

/-! The square-free coefficient of the affine minimally sourced inverse is
the independent sum over all reversed photon permutations. External
propagators are amputated before imposing their mass shell. -/

namespace MarkovScattering.ParticleDiracLine

open Matrix
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The coefficient for one local photon at the source. -/
def affineSource (V : J → SpinMatrix) (T S : Finset J) : SpinMatrix :=
  ∑ j ∈ T, if T.erase j = S then V j else 0

def sourceBoundary (u : Spinor) : SourceRegister J → ℂ :=
  fun a => if a.2 = ∅ then u a.1 else 0

private theorem diagonal_apply_vec (D : Finset J → SpinMatrix)
    (u : SourceRegister J → ℂ) (i : Fin 4) (T : Finset J) :
    (blockDiagonal D *ᵥ u) (i,T) = (D T *ᵥ fun j => u (j,T)) i := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,ite_mul,zero_mul]
  simp

private theorem strictSource_apply_vec (W : Finset J → Finset J → SpinMatrix)
    (u : SourceRegister J → ℂ) (i : Fin 4) (T : Finset J) :
    (strictSource W *ᵥ u) (i,T) =
      ∑ S : Finset J, if S ⊂ T then (W T S *ᵥ fun j => u (j,S)) i else 0 := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,strictSource,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun S _ => by by_cases h : S ⊂ T <;> simp [h])

private theorem affineSource_apply_vec (V : J → SpinMatrix) (u : SourceRegister J → ℂ)
    (i : Fin 4) (T : Finset J) :
    (strictSource (affineSource V) *ᵥ u) (i,T) =
      ∑ j ∈ T, (V j *ᵥ fun a => u (a,T.erase j)) i := by
  rw [strictSource_apply_vec]
  have he (S : Finset J) :
      (if S ⊂ T then (affineSource V T S *ᵥ fun j => u (j,S)) i else 0) =
        ∑ j ∈ T, if T.erase j = S then (V j *ᵥ fun a => u (a,S)) i else 0 := by
    by_cases h : S ⊂ T
    · rw [if_pos h]
      simp only [affineSource,Matrix.sum_mulVec,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : T.erase j = S <;> simp [hj]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro he
      exact h (he ▸ Finset.erase_ssubset hj)
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

/-- A specified reverse word gives the usual local noncommutative
spinor product with the propagator on the newly formed prefix. -/
def responseWord (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u : Spinor) :
    List J → Spinor
  | [] => u
  | j::t => G ((j::t).toFinset) *ᵥ (V j *ᵥ responseWord G V u t)

def responseOrders (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u : Spinor)
    (T : Finset J) : Spinor :=
  ∑ l ∈ orders T, responseWord G V u l

omit [Fintype J] in
private theorem orders_decomp (T : Finset J) (hT : T.Nonempty) :
    orders T = T.attach.biUnion fun j => (orders (T.erase j.val)).map (prependLetter j.val) := by
  ext l
  constructor
  · intro hl
    obtain ⟨hn,he⟩ := (mem_orders T l).1 hl
    cases l with
    | nil => exact (hT.ne_empty (by simpa using he.symm)).elim
    | cons j rest =>
      have hm : j ∈ T := by rw [← he]; simp
      have hnot : j ∉ rest.toFinset := fun h => (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp h)
      have hs : rest.toFinset = T.erase j := by rw [← he,List.toFinset_cons,Finset.erase_insert hnot]
      exact Finset.mem_biUnion.mpr
        ⟨⟨j,hm⟩,Finset.mem_attach _ _,Finset.mem_map.mpr
          ⟨rest,(mem_orders (T.erase j) rest).2 ⟨(List.nodup_cons.mp hn).2,hs⟩,rfl⟩⟩
  · intro hl
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨hn,he⟩ := (mem_orders _ _).1 ht
    apply (mem_orders _ _).2
    change (j.val::t).Nodup ∧ (j.val::t).toFinset = T
    exact ⟨List.nodup_cons.mpr ⟨fun hm => Finset.notMem_erase _ _
      (he ▸ List.mem_toFinset.mpr hm),hn⟩,by simp [he,Finset.insert_erase j.property]⟩

omit [Fintype J] in
@[simp] theorem responseOrders_empty (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u : Spinor) :
    responseOrders G V u ∅ = u := by simp [responseOrders,orders,responseWord,List.permutations_nil]

omit [Fintype J] in
theorem responseOrders_nonempty (G : Finset J → SpinMatrix) (V : J → SpinMatrix) (u : Spinor)
    (T : Finset J) (hT : T.Nonempty) :
    responseOrders G V u T = G T *ᵥ (∑ j ∈ T, V j *ᵥ responseOrders G V u (T.erase j)) := by
  conv_lhs => rw [responseOrders,orders_decomp T hT]
  rw [Finset.sum_biUnion]
  · simp only [Finset.sum_map,prependLetter,Function.Embedding.coeFn_mk]
    apply Eq.trans (Finset.sum_attach T (fun j =>
      ∑ l ∈ orders (T.erase j), responseWord G V u (j::l))) _
    simp only [responseOrders,Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    have he := (mem_orders _ _).1 hl
    simp [responseWord,he.2,Finset.insert_erase hj]
  · intro a _ b _ h
    rw [Function.onFun,Finset.disjoint_left]
    intro l ha hb
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,_,he⟩ := Finset.mem_map.mp hb
    exact h (Subtype.ext ((List.cons.inj he).1.symm))

/-- The coefficient of a single affine sourced inverse is the independent
permutation sum. No ordered tree or coefficient is supplied to the inverse. -/
theorem affineSourcedInverse_eq_orders (D G : Finset J → SpinMatrix) (V : J → SpinMatrix)
    (u : Spinor) (hDG : ∀ S, D S * G S = 1) (h0 : D ∅ = 1) :
    (sourcedKinetic D (affineSource V))⁻¹ *ᵥ sourceBoundary (J := J) u =
      fun a => responseOrders G V u a.2 a.1 := by
  let x : SourceRegister J → ℂ := fun a => responseOrders G V u a.2 a.1
  have hx : sourcedKinetic D (affineSource V) *ᵥ x = sourceBoundary u := by
    funext a
    rcases a with ⟨i,T⟩
    rw [sourcedKinetic,Matrix.sub_mulVec,Pi.sub_apply,diagonal_apply_vec,affineSource_apply_vec]
    change (D T *ᵥ responseOrders G V u T) i -
      (∑ j ∈ T, (V j *ᵥ responseOrders G V u (T.erase j)) i) = _
    by_cases he : T.Nonempty
    · rw [responseOrders_nonempty _ _ _ _ he, Matrix.mulVec_mulVec,hDG,Matrix.one_mulVec]
      simp [sourceBoundary,he.ne_empty,Finset.sum_apply]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp he
      simp [sourceBoundary,h0]
  rw [← hx,Matrix.mulVec_mulVec,sourcedKinetic_inv_mul D G (affineSource V) hDG,Matrix.one_mulVec]

/-- Endpoint kinetic cells are kept at identity in the externally
amputated coefficient. No inverse on an exterior mass shell is used. -/
def amputatedDiagonal (D : Finset J → SpinMatrix) (S : Finset J) : SpinMatrix :=
  if S = ∅ ∨ S = Finset.univ then 1 else D S

def sourceMomentum (p : Momentum) (q : J → Momentum) (S : Finset J) : Momentum :=
  p + ∑ j ∈ S, q j

theorem diracSourcedInverse_eq_orders (m : ℂ) (p : Momentum) (q e : J → Momentum) (u : Spinor)
    (h : ∀ S : Finset J, S ≠ ∅ → S ≠ Finset.univ → virtuality (sourceMomentum p q S) m ≠ 0) :
    let D := amputatedDiagonal (fun S => freeKinetic (sourceMomentum p q S) m)
    let G := amputatedDiagonal (fun S => freePropagator (sourceMomentum p q S) m)
    let V := fun j => slash (e j)
    (sourcedKinetic D (affineSource V))⁻¹ *ᵥ sourceBoundary u = fun a => responseOrders G V u a.2 a.1 := by
  dsimp only
  apply affineSourcedInverse_eq_orders
  · intro S
    by_cases he : S=∅ ∨ S=Finset.univ
    · simp [amputatedDiagonal,he]
    · simp only [amputatedDiagonal,if_neg he]
      exact (freePropagator_inverse _ _ (h S (fun h => he (.inl h)) (fun h => he (.inr h)))).1
  · simp [amputatedDiagonal]

end
end MarkovScattering.ParticleDiracLine
