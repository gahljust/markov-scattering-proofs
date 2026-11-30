import MarkovScattering.ChargedSpectrumSites
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! A finite propagator sum has exactly its nonzero net residues as its
simple poles. Several internal masses cannot represent one scalar channel
unless all other net residues vanish. -/

namespace MarkovScattering.ChargedSpectrum

open Filter Topology
noncomputable section

section Distinct

variable {K : Type*} [NontriviallyNormedField K] [DecidableEq K]

def poleSum (S : Finset K) (r : K → K) (s : K) : K :=
  ∑ μ ∈ S, r μ / (s-μ)

def netAt (S : Finset K) (r : K → K) (x : K) : K :=
  if x ∈ S then r x else 0

private theorem residue_limit (S : Finset K) (r : K → K) (b x : K) :
    Tendsto (fun s => (s-x)*(b+poleSum S r s)) (𝓝[≠] x) (𝓝 (netAt S r x)) := by
  have term (μ : K) : Tendsto (fun s => (s-x)*(r μ / (s-μ))) (𝓝[≠] x)
      (𝓝 (if μ=x then r μ else 0)) := by
    by_cases h : μ=x
    · subst μ
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ x := hs
      rw [div_eq_inv_mul,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hs'),one_mul]
    · rw [if_neg h]
      have hc : ContinuousAt (fun s : K => (s-x)*(r μ/(s-μ))) x :=
        (continuousAt_id.sub continuousAt_const).mul
          (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (Ne.symm h)))
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({x}ᶜ : Set K)))
  have ht : Tendsto (fun s : K => (s-x)*b) (𝓝[≠] x) (𝓝 0) := by
    have hc : ContinuousAt (fun s : K => (s-x)*b) x :=
      (continuousAt_id.sub continuousAt_const).mul continuousAt_const
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({x}ᶜ : Set K)))
  have hf := ht.add (tendsto_finset_sum S (fun μ _ => term μ))
  simpa only [poleSum,netAt,mul_add,Finset.mul_sum,Finset.sum_ite_eq',zero_add] using hf

private theorem eventually_away (S : Finset K) (x : K) :
    ∀ᶠ s in 𝓝[≠] x, s ∉ S := by
  classical
  have term (μ : K) : ∀ᶠ s in 𝓝[≠] x, s ≠ μ := by
    by_cases h : μ=x
    · subst μ
      exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin (Ne.symm h)
  have hf := (Filter.eventually_all_finset S).2 (fun μ _ => term μ)
  exact hf.mono (fun _ hs hm => hs _ hm rfl)

private theorem poleSum_eq_of_netAt (S T : Finset K) (r q : K → K)
    (h : ∀ x, netAt S r x = netAt T q x) (s : K) :
    poleSum S r s = poleSum T q s := by
  have hs : poleSum S r s = ∑ x ∈ S∪T, netAt S r x / (s-x) := by
    unfold poleSum
    calc
      _ = ∑ x ∈ S, netAt S r x / (s-x) :=
        Finset.sum_congr rfl (fun x hx => by simp [netAt,hx])
      _ = _ := Finset.sum_subset Finset.subset_union_left (fun x _ hx => by simp [netAt,hx])
  have ht : poleSum T q s = ∑ x ∈ S∪T, netAt T q x / (s-x) := by
    unfold poleSum
    calc
      _ = ∑ x ∈ T, netAt T q x / (s-x) :=
        Finset.sum_congr rfl (fun x hx => by simp [netAt,hx])
      _ = _ := Finset.sum_subset Finset.subset_union_right (fun x _ hx => by simp [netAt,hx])
  rw [hs,ht]
  exact Finset.sum_congr rfl (fun x _ => by rw [h x])

/-- Equality at every off-pole energy is equivalent to equality of the
constant regular parts and of all net residues. Applies over both ℝ and ℂ. -/
theorem poleSum_agreement_iff (S T : Finset K) (r q : K → K) (b c : K) :
    (∀ s, s ∉ S → s ∉ T → b+poleSum S r s = c+poleSum T q s) ↔
      b=c ∧ ∀ x, netAt S r x = netAt T q x := by
  constructor
  · intro h
    have hn (x : K) : netAt S r x = netAt T q x := by
      have he : (fun s => (s-x)*(b+poleSum S r s)) =ᶠ[𝓝[≠] x]
          (fun s => (s-x)*(c+poleSum T q s)) := by
        filter_upwards [eventually_away S x,eventually_away T x] with s hs ht
        rw [h s hs ht]
      exact tendsto_nhds_unique ((residue_limit S r b x).congr' he) (residue_limit T q c x)
    refine ⟨?_,hn⟩
    have hex : ∃ s : K, s ∉ S ∧ s ∉ T :=
      ((eventually_away S 0).and (eventually_away T 0)).exists
    obtain ⟨s,hs,ht⟩ := hex
    exact add_right_cancel (by simpa only [poleSum_eq_of_netAt S T r q hn s] using h s hs ht)
  · rintro ⟨rfl,h⟩ s _ _
    rw [poleSum_eq_of_netAt S T r q h s]

/-- A scalar propagator with pole ν can represent the sum exactly if its
residue is the net residue at ν and all other masses have zero net residue. -/
theorem poleSum_eq_single_iff (S : Finset K) (r : K → K) (b c d ν : K) :
    (∀ s, s ∉ S → s ≠ ν → b+poleSum S r s = d+c/(s-ν)) ↔
      b=d ∧ ∀ x, netAt S r x = if x=ν then c else 0 := by
  simpa [poleSum,netAt] using (poleSum_agreement_iff S {ν} r (fun _ => c) b d)

end Distinct
section Repeated

variable {K I : Type*} [NontriviallyNormedField K] [DecidableEq K] [Fintype I]

/-- Repeated mass labels first combine coherently in their common residue. -/
theorem poleSum_group_equal_masses (mass : I → K) (r : I → K) (s : K) :
    (∑ i, r i / (s-mass i)) =
      poleSum (Finset.univ.image mass) (fun x => ∑ i ∈ Finset.univ.filter (fun i => mass i = x), r i) s := by
  symm
  unfold poleSum
  simp only [Finset.sum_div]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image mass)
    (g := mass) (fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩) (fun i => r i / (s-mass i))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

end Repeated

section TwoSites

open Matrix Sites

/-- A normalized reversible walk on two indistinguishable sites. -/
def twoPoleWalk : Matrix (Fin 2) (Fin 2) ℂ := !![1/2,1/2;1/2,1/2]

theorem twoPoleWalk_nonneg (i j : Fin 2) : 0 ≤ (twoPoleWalk i j).re := by
  fin_cases i <;> fin_cases j <;> norm_num [twoPoleWalk]

theorem twoPoleWalk_rows (i : Fin 2) : ∑ j, twoPoleWalk i j = 1 := by
  fin_cases i <;> norm_num [twoPoleWalk,Fin.sum_univ_two]

theorem twoPoleWalk_reversible (i j : Fin 2) :
    (1/2 : ℂ) * twoPoleWalk i j = (1/2 : ℂ) * twoPoleWalk j i := by
  fin_cases i <;> fin_cases j <;> rfl

def twoPoleFrame : Frame twoPoleWalk where
  synth := !![1,1;1,-1]
  analyze := !![1/2,1/2;1/2,-(1/2)]
  gain := ![1,0]
  synth_analyze := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  analyze_synth := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  kernel_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [twoPoleWalk,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,Matrix.vecMul,dotProduct]

/-- Preparing and reading the first site (an equal superposition after
normalization) exposes both squared masses 1 and 2, each with residue 1/2. -/
theorem twoPoleWalk_green (s : ℝ) :
    twoPoleFrame.green 1 1 s 0 0 =
      ((poleSum ({1,2} : Finset ℝ) (fun _ => 1/2) s : ℝ) : ℂ) := by
  norm_num [Frame.green,Frame.denominator,Frame.mass,twoPoleFrame,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.diagonal_apply,Matrix.vecMul,dotProduct,poleSum,Finset.sum_pair (by norm_num : (1:ℝ) ≠ 2)]
  simp only [div_eq_inv_mul]

/-- Two genuine mass residues obstruct a single-channel representation,
even allowing an arbitrary constant regular contribution. -/
theorem twoPoleWalk_no_single :
    ¬ ∃ b c ν : ℝ, ∀ s : ℝ, s ∉ ({1,2} : Finset ℝ) → s ≠ ν →
      twoPoleFrame.green 1 1 s 0 0 = (b+c/(s-ν) : ℝ) := by
  rintro ⟨b,c,ν,h⟩
  have htest : ∀ s : ℝ, s ∉ ({1,2} : Finset ℝ) → s ≠ ν →
      0 + poleSum ({1,2} : Finset ℝ) (fun _ => 1/2) s = b+c/(s-ν) := by
    intro s hs hν
    have he := h s hs hν
    rw [twoPoleWalk_green] at he
    simpa using Complex.ofReal_injective he
  have hn := ((poleSum_eq_single_iff ({1,2} : Finset ℝ) (fun _ => 1/2) 0 c b ν).1 htest).2
  have h₁ := hn 1
  have h₂ := hn 2
  by_cases he : (1 : ℝ)=ν
  · rw [← he] at h₂
    norm_num [netAt] at h₂
  · norm_num [netAt,he] at h₁

end TwoSites

end
end MarkovScattering.ChargedSpectrum
