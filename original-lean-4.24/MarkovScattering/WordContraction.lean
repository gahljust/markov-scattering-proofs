import MarkovScattering.WordResidueLimit
import Mathlib.Data.Finset.Sort

open scoped BigOperators Topology
open Filter

namespace MarkovScattering.WordResidue

open WordGeometry WordPlanarTrees

variable {m : ℕ}

/-- The gaps of the polygon after cutting out a channel, kept in their original order. -/
def outside (J : Finset (Fin m)) : Finset (Fin m) := Finset.univ \ J

/-- Map consecutive labels of the contracted polygon to the surviving original gaps. -/
noncomputable def survivingGap (J : Finset (Fin m)) : Fin (outside J).card ↪o Fin m :=
  (outside J).orderEmbOfFin rfl

theorem survivingGap_notMem (J : Finset (Fin m)) (i : Fin (outside J).card) :
    survivingGap J i ∉ J :=
  (Finset.mem_sdiff.mp ((outside J).orderEmbOfFin_mem rfl i)).2

theorem survivingGap_map_univ (J : Finset (Fin m)) :
    Finset.univ.map (survivingGap J).toEmbedding = outside J :=
  (outside J).map_orderEmbOfFin_univ rfl

/-- Slack on the contracted polygon: adjoin the removed channel before evaluating
the original slack. -/
noncomputable def contractedDatum {K : Type*} (D : Finset (Fin m) → K)
    (J : Finset (Fin m)) (A : Finset (Fin (outside J).card)) : K :=
  contractedSlack D J (A.map (survivingGap J).toEmbedding)

private theorem adj_of_no_between {k : ℕ} {i j : Fin k} (hne : i ≠ j)
    (hNo : ∀ l : Fin k, ¬ (i < l ∧ l < j) ∧ ¬ (j < l ∧ l < i)) :
    (lineGraph k).Adj i j := by
  change i.val + 1 = j.val ∨ j.val + 1 = i.val
  rcases lt_or_gt_of_ne hne with hij | hji
  · left
    by_contra! h
    have hij' : i.val < j.val := hij
    let l : Fin k := ⟨i.val + 1, by have := j.isLt; omega⟩
    exact (hNo l).1 ⟨by change i.val < i.val + 1; omega,
      by change i.val + 1 < j.val; omega⟩
  · right
    by_contra! h
    have hji' : j.val < i.val := hji
    let l : Fin k := ⟨j.val + 1, by have := i.isLt; omega⟩
    exact (hNo l).2 ⟨by change j.val < j.val + 1; omega,
      by change j.val + 1 < i.val; omega⟩

/-- An increasing relabelling reflects adjacency: two consecutive images
cannot have an intermediate original label in the smaller alphabet. -/
theorem ordered_embedding_reflects_adj {k : ℕ} (e : Fin k ↪o Fin m) {i j : Fin k}
    (hAdj : (lineGraph m).Adj (e i) (e j)) : (lineGraph k).Adj i j := by
  apply adj_of_no_between
  · intro h
    exact (lineGraph m).loopless _ (h ▸ hAdj)
  · intro l
    have he := e.strictMono
    change (e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val at hAdj
    constructor
    · rintro ⟨hil, hlj⟩
      have h₁ : (e i).val < (e l).val := he hil
      have h₂ : (e l).val < (e j).val := he hlj
      omega
    · rintro ⟨hjl, hli⟩
      have h₁ : (e j).val < (e l).val := he hjl
      have h₂ : (e l).val < (e i).val := he hli
      omega

private theorem contracted_adj_of_both_touch {J : Finset (Fin m)} (hJ : Interval J)
    {i j : Fin (outside J).card} (hne : i ≠ j)
    {u v : Fin m} (hu : u ∈ J) (hv : v ∈ J)
    (hi : (lineGraph m).Adj (survivingGap J i) u)
    (hj : (lineGraph m).Adj (survivingGap J j) v) :
    (lineGraph (outside J).card).Adj i j := by
  apply adj_of_no_between hne
  intro l
  have he := (survivingGap J).strictMono
  change (survivingGap J i).val + 1 = u.val ∨ u.val + 1 = (survivingGap J i).val at hi
  change (survivingGap J j).val + 1 = v.val ∨ v.val + 1 = (survivingGap J j).val at hj
  constructor
  · rintro ⟨hil, hlj⟩
    have h₁ : (survivingGap J i).val < (survivingGap J l).val := he hil
    have h₂ : (survivingGap J l).val < (survivingGap J j).val := he hlj
    apply survivingGap_notMem J l
    apply hJ u hu v hv
    · change u.val ≤ (survivingGap J l).val
      omega
    · change (survivingGap J l).val ≤ v.val
      omega
  · rintro ⟨hjl, hli⟩
    have h₁ : (survivingGap J j).val < (survivingGap J l).val := he hjl
    have h₂ : (survivingGap J l).val < (survivingGap J i).val := he hli
    apply survivingGap_notMem J l
    apply hJ v hv u hu
    · change v.val ≤ (survivingGap J l).val
      omega
    · change (survivingGap J l).val ≤ u.val
      omega

private theorem surviving_disjoint (J : Finset (Fin m)) (A : Finset (Fin (outside J).card)) :
    Disjoint (A.map (survivingGap J).toEmbedding) J := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
  exact survivingGap_notMem J a hj

private theorem separated_surviving {J : Finset (Fin m)} {A B : Finset (Fin (outside J).card)}
    (h : Separated (lineGraph (outside J).card) A B) :
    Separated (lineGraph m) (A.map (survivingGap J).toEmbedding)
      (B.map (survivingGap J).toEmbedding) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hj
    have he' := (survivingGap J).toEmbedding.injective he
    exact Finset.disjoint_left.mp h.1 (he'.symm ▸ ha) hb
  · intro i hi j hj hAdj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
    exact h.2 a ha b hb (ordered_embedding_reflects_adj (survivingGap J) hAdj)

private theorem separated_channel_one_side {J : Finset (Fin m)} (hJ : Interval J)
    {A B : Finset (Fin (outside J).card)} (h : Separated (lineGraph (outside J).card) A B) :
    Separated (lineGraph m) (A.map (survivingGap J).toEmbedding) J ∨
      Separated (lineGraph m) (B.map (survivingGap J).toEmbedding) J := by
  classical
  by_cases hA : ∀ a ∈ A.map (survivingGap J).toEmbedding, ∀ j ∈ J, ¬ (lineGraph m).Adj a j
  · exact Or.inl ⟨surviving_disjoint J A, hA⟩
  · right
    push_neg at hA
    obtain ⟨x, hx, u, hu, hAdj⟩ := hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    refine ⟨surviving_disjoint J B, ?_⟩
    intro y hy v hv hAdj'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    have hne : a ≠ b := fun he => Finset.disjoint_left.mp h.1 (he ▸ ha) hb
    exact h.2 a ha b hb (contracted_adj_of_both_touch hJ hne hu hv hAdj hAdj')

private theorem separated_union_right {A B J : Finset (Fin m)}
    (hAB : Separated (lineGraph m) A B) (hAJ : Separated (lineGraph m) A J) :
    Separated (lineGraph m) A (B ∪ J) := by
  refine ⟨Finset.disjoint_union_right.mpr ⟨hAB.1, hAJ.1⟩, ?_⟩
  intro x hx y hy
  exact (Finset.mem_union.mp hy).elim (hAB.2 x hx y) (hAJ.2 x hx y)

/-- The contracted slack adds on separated sets of surviving gaps. The two
possible neighbours of the removed interval become adjacent after contraction,
so distinct separated sets cannot both touch the removed interval. -/
theorem contractedDatum_additive {K : Type*} [Field K] (D : Finset (Fin m) → K)
    (J : Finset (Fin m)) (hJ : Interval J) (hZero : D J = 0)
    (hAdd : AdditiveOn (lineGraph m) D Finset.univ) :
    AdditiveOn (lineGraph (outside J).card) (contractedDatum D J) Finset.univ := by
  intro A B _ h
  let A' := A.map (survivingGap J).toEmbedding
  let B' := B.map (survivingGap J).toEmbedding
  have hAB : Separated (lineGraph m) A' B' := separated_surviving h
  have hBA : Separated (lineGraph m) B' A' :=
    ⟨hAB.1.symm, fun x hx y hy he => hAB.2 y hy x hx he.symm⟩
  change D ((A ∪ B).map (survivingGap J).toEmbedding ∪ J) =
    D (A' ∪ J) + D (B' ∪ J)
  rw [Finset.map_union]
  change D ((A' ∪ B') ∪ J) = D (A' ∪ J) + D (B' ∪ J)
  rcases separated_channel_one_side hJ h with hAJ | hBJ
  · rw [Finset.union_assoc, hAdd (Finset.subset_univ _) (separated_union_right hAB hAJ),
      hAdd (Finset.subset_univ _) hAJ, hZero, add_zero]
  · rw [Finset.union_comm A' B', Finset.union_assoc,
      hAdd (Finset.subset_univ _) (separated_union_right hBA hBJ),
      hAdd (Finset.subset_univ _) hBJ, hZero, add_zero, add_comm]

theorem contracted_union_proper {J : Finset (Fin m)}
    {A : Finset (Fin (outside J).card)} (hA : A.Nonempty) (hp : A ⊂ Finset.univ) :
    (A.map (survivingGap J).toEmbedding ∪ J).Nonempty ∧
      A.map (survivingGap J).toEmbedding ∪ J ⊂ Finset.univ ∧
      A.map (survivingGap J).toEmbedding ∪ J ≠ J := by
  obtain ⟨a, ha⟩ := hA
  have ham : survivingGap J a ∈ A.map (survivingGap J).toEmbedding ∪ J :=
    Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  refine ⟨⟨_, ham⟩, ?_, fun he => survivingGap_notMem J a
    (Eq.mp (congrArg (fun S => survivingGap J a ∈ S) he) ham)⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr hp.2
  have hbA := (Finset.mem_sdiff.mp hb).2
  intro hEq
  have hbm : survivingGap J b ∈ A.map (survivingGap J).toEmbedding ∪ J :=
    Eq.mp (congrArg (fun S => survivingGap J b ∈ S) hEq.symm) (Finset.mem_univ _)
  have hbm := Finset.mem_union.mp hbm
  rcases hbm with hb' | hb'
  · obtain ⟨b', hb', he⟩ := Finset.mem_map.mp hb'
    have he' : b' = b := (survivingGap J).injective he
    exact hbA (he' ▸ hb')
  · exact survivingGap_notMem J b hb'

theorem contractedDatum_nonzero {K : Type*} [Field K] (D : Finset (Fin m) → K)
    (J : Finset (Fin m)) (hN : ∀ U, U.Nonempty → U ⊂ Finset.univ → U ≠ J → D U ≠ 0)
    (A : Finset (Fin (outside J).card)) (hn : A.Nonempty) (hp : A ⊂ Finset.univ) :
    contractedDatum D J A ≠ 0 := by
  obtain ⟨hU, hUp, hUJ⟩ := contracted_union_proper hn hp
  exact hN _ hU hUp hUJ

/-- The contracted ordering factor is the planar cubic amplitude on the
remaining ordered gaps. -/
theorem contracted_rootOrderSum_eq_amplitude {K : Type*} [Field K] (D : Finset (Fin m) → K)
    (J : Finset (Fin m)) (hJ : Interval J) (hZero : D J = 0)
    (hAdd : AdditiveOn (lineGraph m) D Finset.univ)
    (hN : ∀ U, U.Nonempty → U ⊂ Finset.univ → U ≠ J → D U ≠ 0) :
    rootOrderSum (contractedSlack D J) (outside J) =
      amplitude (contractedDatum D J) Finset.univ := by
  calc
    _ = rootOrderSum (contractedSlack D J) (Finset.univ.map (survivingGap J).toEmbedding) :=
      congrArg (rootOrderSum (contractedSlack D J)) (survivingGap_map_univ J).symm
    _ = _ := by
      rw [rootOrderSum_map]
      exact rootOrderSum_eq_amplitude _ _ (interval_univ _)
        (contractedDatum_additive D J hJ hZero hAdd)
        (fun A hp hn => contractedDatum_nonzero D J hN A hn hp)

/-- Both factors in the channel residue are independently enumerated lower
planar diagrams, on the channel and the contracted polygon. -/
theorem residueProduct_eq_lowerAmplitudes {K : Type*} [Field K] (D : Finset (Fin m) → K)
    (J : Finset (Fin m)) (hJ : Interval J) (hZero : D J = 0)
    (hAdd : AdditiveOn (lineGraph m) D Finset.univ)
    (hN : ∀ U, U.Nonempty → U ⊂ Finset.univ → U ≠ J → D U ≠ 0) :
    rootOrderSum D J * rootOrderSum (contractedSlack D J) (outside J) =
      amplitude D J * amplitude (contractedDatum D J) Finset.univ := by
  rw [rootOrderSum_eq_amplitude D J hJ (hAdd.mono (Finset.subset_univ _)),
    contracted_rootOrderSum_eq_amplitude D J hJ hZero hAdd hN]
  intro U hp hn
  exact hN U hn (Finset.ssubset_of_ssubset_of_subset hp (Finset.subset_univ _)) hp.ne

/-- The normalized observation has the product of the lower restricted and
contracted planar tree amplitudes as its channel residue. -/
theorem tendsto_facet_mul_normalized_return_lowerAmplitudes {A : Type*} {f : Filter A}
    (hm : 2 ≤ m) (c : Finset (Fin m) → ℝ) (y : A → Fin m → ℝ) (y₀ : Fin m → ℝ)
    (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hsum : ∀ a, ∑ i, y a i = scale c) (hi : ∀ a, InInterior c (y a))
    (hY : ∀ i, Tendsto (fun a => y a i) f (𝓝 (y₀ i)))
    {J : Finset (Fin m)} (hJ : J.Nonempty) (hProper : J ≠ Finset.univ) (hI : Interval J)
    (hZero : slack c y₀ J = 0) (hR : InRegion c y₀)
    (hRest : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → I ≠ J → 0 < slack c y₀ I) :
    Tendsto (fun a => slack c (y a) J *
      ((planarReturn hm c (y a) hc (hsum a) (hi a) - 1) / scale c ^ (m - 1))) f
      (𝓝 (amplitude (slack c y₀) J *
        amplitude (contractedDatum (slack c y₀) J) Finset.univ)) := by
  rw [← residueProduct_eq_lowerAmplitudes _ J hI hZero (slack_additive c y₀)]
  · exact tendsto_facet_mul_normalized_return hm c y y₀ hc hsum hi hY hJ hProper hZero hR hRest
  · intro U hU hp hne
    exact (other_subset_pos_of_single_facet c y₀ J hR hRest U hU hp.ne hne).ne'

end MarkovScattering.WordResidue
