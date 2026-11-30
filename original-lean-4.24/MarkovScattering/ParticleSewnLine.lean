import MarkovScattering.ParticleDiracLineGauge

/-! Two oriented charged tree lines joined by one virtual photon. External
photon labels are distributed between the lines by a sum over all subsets.
For identical fermions this is one endpoint pairing. -/

namespace MarkovScattering.ParticleSewnLine

open scoped BigOperators Matrix
open ParticleDiracLine

noncomputable section

/-- All fermionic and coupling data for one oriented charged line. -/
structure Line where
  mass : ℂ
  charge : ℂ
  initial : Momentum
  final : Momentum
  source : Spinor
  sink : Spinor

def Line.OnShell (L : Line) : Prop :=
  freeKinetic L.initial L.mass *ᵥ L.source = 0 ∧ L.sink ᵥ* freeKinetic L.final L.mass = 0

/-- Prepare boundary spinors by the two on-shell numerator projections. -/
def Line.prepare (m c : ℂ) (p pf : Momentum) (u v : Spinor) : Line :=
  ⟨m,c,p,pf,freeNumerator p m *ᵥ u,v ᵥ* freeNumerator pf m⟩

theorem Line.prepare_onShell (m c : ℂ) (p pf : Momentum) (u v : Spinor)
    (hp : virtuality p m = 0) (hq : virtuality pf m = 0) :
    (Line.prepare m c p pf u v).OnShell :=
  ⟨(numerator_on_shell p m hp u v).1, (numerator_on_shell pf m hq u v).2⟩

/-- The exchanged polarization varies linearly. The observation is the
positive local phase experiment for the full single-line Bose sum. -/
def currentMap {n : ℕ} (L : Line) (k : Momentum) (q e : Fin n → Momentum) :
    Momentum →ₗ[ℂ] ℂ where
  toFun ε := L.charge * photonObserve L.mass L.initial k q
    (fun j => L.charge • e j) ε L.source L.sink
  map_add' ε η := by
    simp only [photonObserve_eq_line]
    rw [show ε + η = ε + (1 : ℂ) • η by simp, photonLine_add_scaled, one_mul, mul_add]
  map_smul' c ε := by
    simp only [photonObserve_eq_line, RingHom.id_apply, smul_eq_mul]
    rw [show c • ε = (0 : Momentum) + c • ε by simp, photonLine_add_scaled]
    have hz : photonLine L.mass L.initial k q (fun j => L.charge • e j) 0 L.source L.sink = 0 := by
      simp [photonLine, orderedPhotonTerm, slash]
    rw [hz, zero_add]
    ring

def current {n : ℕ} (L : Line) (k : Momentum) (q e : Fin n → Momentum) (i : Fin 4) : ℂ :=
  currentMap L k q e (Pi.single i 1)

theorem current_eval {n : ℕ} (L : Line) (k : Momentum) (q e : Fin n → Momentum) (ε : Momentum) :
    (∑ i, current L k q e i * ε i) = currentMap L k q e ε := by
  have hε : (∑ i : Fin 4, ε i • (Pi.single i 1 : Momentum)) = ε := by
    rw [← Finset.univ_sum_single ε]
    apply Finset.sum_congr rfl
    intro i _
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  conv_rhs => rw [← hε, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact mul_comm _ _

/-- The zero-incident-photon current reduces to the covariant QED
vertex, including the coupling at the exchange. -/
theorem current_no_incident (L : Line) (k : Momentum) (q e : Fin 0 → Momentum) (i : Fin 4) :
    current L k q e i = L.charge * (L.sink ⬝ᵥ (slash (Pi.single i 1) *ᵥ L.source)) := by
  change L.charge * photonObserve L.mass L.initial k q (fun j => L.charge • e j)
    (Pi.single i 1) L.source L.sink = _
  rw [photonObserve_eq_line]
  have ho (G : Fin 1 → SpinMatrix) (V : Fin 0 → SpinMatrix) :
      outgoing G V L.sink 0 = L.sink := by
    have hz : (0 : Fin (0+1)) = Fin.last 0 := by apply Fin.ext; rfl
    rw [hz, outgoing_last]
  simp [photonLine, orderedPhotonTerm, ho]

/-- All the propagators in the marked-order Ward identity are regular. -/
def Regular {n : ℕ} (L : Line) (k : Momentum) (q : Fin n → Momentum) : Prop :=
  (∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
    virtuality (prefixMomentum L.initial (q ∘ σ) i.succ) L.mass ≠ 0) ∧
  (∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
    virtuality (prefixMomentum L.initial (q ∘ σ) i.castSucc + k) L.mass ≠ 0)

theorem currentMap_ward {n : ℕ} (L : Line) (k : Momentum) (q e : Fin n → Momentum)
    (hL : L.OnShell) (hend : L.initial + (∑ i, q i) + k = L.final)
    (hreg : Regular L k q) : currentMap L k q e k = 0 := by
  change L.charge * photonObserve L.mass L.initial k q (fun j => L.charge • e j) k L.source L.sink = 0
  rw [photonObserve_eq_line, photonLine_ward _ _ _ _ _ _ _ hL.1 (hend ▸ hL.2) hreg.1 hreg.2, mul_zero]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Enumerate a subset only to apply the existing marked permutation sum;
all internal orders of that subset are still included. -/
def subsetLabels (S : Finset J) : Fin (Fintype.card S) → J :=
  fun i => ((Fintype.equivFin S).symm i : S).val

def assignedCurrent (L : Line) (k : Momentum) (q e : J → Momentum) (S : Finset J) : Fin 4 → ℂ :=
  current L k (q ∘ subsetLabels S) (e ∘ subsetLabels S)

omit [Fintype J] [DecidableEq J] in
theorem sum_subsetLabels (S : Finset J) (q : J → Momentum) :
    (∑ i, (q ∘ subsetLabels S) i) = ∑ j ∈ S, q j := by
  classical
  calc
    _ = ∑ x : S, q x.val := Equiv.sum_comp (Fintype.equivFin S).symm (fun x : S => q x.val)
    _ = _ := Finset.sum_coe_sort S q

omit [Fintype J] [DecidableEq J] in
theorem subsetLabels_injective (S : Finset J) : Function.Injective (subsetLabels S) :=
  fun _ _ h => (Fintype.equivFin S).symm.injective (Subtype.ext h)

omit [Fintype J] [DecidableEq J] in
theorem subsetLabels_mem (S : Finset J) (i : Fin (Fintype.card S)) : subsetLabels S i ∈ S :=
  ((Fintype.equivFin S).symm i : S).property

omit [Fintype J] in
private theorem unordered_prefix (S : Finset J) (q : J → Momentum)
    (σ : Equiv.Perm (Fin (Fintype.card S))) (j : Fin (Fintype.card S + 1)) (p : Momentum) :
    let f := subsetLabels S ∘ σ
    let T := (Finset.univ.filter (fun i : Fin (Fintype.card S) => i.val < j.val)).image f
    T ⊆ S ∧ prefixMomentum p ((q ∘ subsetLabels S) ∘ σ) j = p + ∑ t ∈ T, q t := by
  dsimp only
  constructor
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact subsetLabels_mem S (σ i)
  · unfold prefixMomentum
    rw [Finset.sum_image ((subsetLabels_injective S).comp σ.injective).injOn]
    rfl

/-- A coordinate-free internal regularity condition on a line's assigned
incident labels. Before the exchange at least one incident label has
entered. After the exchange at least one incident label is still absent. -/
def SubsetRegular (L : Line) (k : Momentum) (q : J → Momentum) (S : Finset J) : Prop :=
  (∀ T, T ⊆ S → T.Nonempty → virtuality (L.initial + ∑ j ∈ T, q j) L.mass ≠ 0) ∧
  (∀ T, T ⊂ S → virtuality (L.initial + (∑ j ∈ T, q j) + k) L.mass ≠ 0)

omit [Fintype J] in
theorem SubsetRegular.regular (L : Line) (k : Momentum) (q : J → Momentum) (S : Finset J)
    (h : SubsetRegular L k q S) : Regular L k (q ∘ subsetLabels S) := by
  constructor
  · intro σ j
    obtain ⟨hS, hM⟩ := unordered_prefix S q σ j.succ L.initial
    rw [hM]
    apply h.1 _ hS
    exact ⟨subsetLabels S (σ j), Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self j.val⟩, rfl⟩⟩
  · intro σ j
    obtain ⟨hS, hM⟩ := unordered_prefix S q σ j.castSucc L.initial
    rw [hM]
    apply h.2
    apply Finset.ssubset_iff_subset_ne.mpr ⟨hS, ?_⟩
    intro he
    have hmem : subsetLabels S (σ j) ∈
        (Finset.univ.filter (fun i : Fin (Fintype.card S) => i.val < j.castSucc.val)).image
          (subsetLabels S ∘ σ) :=
      he.ge ((subsetLabels_mem S (σ j)))
    obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hmem
    have heq := σ.injective ((subsetLabels_injective S) hij)
    subst i
    exact (Nat.lt_irrefl j.val) (Finset.mem_filter.mp hi).2

/-- The exchanged photon flows into the first line and out of the second.
The line endpoint momenta determine the exchanged momentum separately for
each photon assignment. -/
def transfer (L : Line) (q : J → Momentum) (S : Finset J) : Momentum :=
  L.final - (L.initial + ∑ j ∈ S, q j)

omit [Fintype J] [DecidableEq J] in
theorem transfer_ends_left (L : Line) (q : J → Momentum) (S : Finset J) :
    L.initial + (∑ i, (q ∘ subsetLabels S) i) + transfer L q S = L.final := by
  rw [sum_subsetLabels]
  unfold transfer
  abel

theorem transfer_ends_right (L R : Line) (q : J → Momentum) (S : Finset J)
    (h : L.initial + R.initial + (∑ j, q j) = L.final + R.final) :
    R.initial + (∑ i, (q ∘ subsetLabels Sᶜ) i) + -transfer L q S = R.final := by
  rw [sum_subsetLabels]
  have hsplit := Finset.sum_compl_add_sum S q
  unfold transfer
  rw [← hsplit] at h
  calc
    _ = L.initial + R.initial + ((∑ j ∈ Sᶜ, q j) + (∑ j ∈ S, q j)) - L.final := by abel
    _ = _ := by rw [h]; abel

/-- Minkowski inverse metric in the component basis. Each current coordinate
is evaluation on a contravariant basis vector. -/
def metricSign (i : Fin 4) : ℂ := if i = 0 then 1 else -1

def longitudinal (k : Momentum) (A : Fin 4 → ℂ) : ℂ := ∑ i, A i * k i

/-- The common overall QED phase is omitted. The exchanged kernel is the
Feynman metric term plus a covariant-gauge longitudinal modification. -/
def exchange (ξ : ℂ) (k : Momentum) (A B : Fin 4 → ℂ) : ℂ :=
  (∑ i, metricSign i * A i * B i) / minkowskiSquare k +
    ξ * longitudinal k A * longitudinal k B / (minkowskiSquare k)^2

def sewn (ξ : ℂ) (L R : Line) (q e : J → Momentum) : ℂ :=
  ∑ S : Finset J, exchange ξ (transfer L q S)
    (assignedCurrent L (transfer L q S) q e S)
    (assignedCurrent R (-transfer L q S) q e Sᶜ)

omit [Fintype J] [DecidableEq J] in
/-- Per-assignment conservation of the measured current on the first line. -/
theorem assignedCurrent_left_ward (L : Line) (q e : J → Momentum) (S : Finset J)
    (hL : L.OnShell) (hreg : Regular L (transfer L q S) (q ∘ subsetLabels S)) :
    longitudinal (transfer L q S) (assignedCurrent L (transfer L q S) q e S) = 0 := by
  unfold longitudinal assignedCurrent
  rw [current_eval]
  exact currentMap_ward _ _ _ _ hL (transfer_ends_left L q S) hreg

/-- Conservation on the second line, using global momentum conservation
rather than assuming independent routed endpoints. -/
theorem assignedCurrent_right_ward (L R : Line) (q e : J → Momentum) (S : Finset J)
    (hmom : L.initial + R.initial + (∑ j, q j) = L.final + R.final)
    (hR : R.OnShell) (hreg : Regular R (-transfer L q S) (q ∘ subsetLabels Sᶜ)) :
    longitudinal (-transfer L q S) (assignedCurrent R (-transfer L q S) q e Sᶜ) = 0 := by
  unfold longitudinal assignedCurrent
  rw [current_eval]
  exact currentMap_ward _ _ _ _ hR (transfer_ends_right L R q S hmom) hreg

theorem longitudinal_neg (k : Momentum) (A : Fin 4 → ℂ) :
    longitudinal (-k) A = -longitudinal k A := by
  simp [longitudinal, Finset.sum_neg_distrib]

/-- The second current also vanishes against the momentum convention of the
first line, as required in the common exchange tensor. -/
theorem assignedCurrent_right_conserved (L R : Line) (q e : J → Momentum) (S : Finset J)
    (hmom : L.initial + R.initial + (∑ j, q j) = L.final + R.final)
    (hR : R.OnShell) (hreg : SubsetRegular R (-transfer L q S) q Sᶜ) :
    longitudinal (transfer L q S) (assignedCurrent R (-transfer L q S) q e Sᶜ) = 0 := by
  have h := assignedCurrent_right_ward L R q e S hmom hR (hreg.regular _ _ _ _)
  simpa only [longitudinal_neg, neg_eq_zero] using h

/-- At regular exchange channels, changing the covariant gauge parameter
does not change any term of the sewn amplitude. Current conservation on
one line already suffices to remove the rank-one longitudinal term. -/
theorem sewn_gauge_independent (ξ ζ : ℂ) (L R : Line) (q e : J → Momentum)
    (hL : L.OnShell)
    (hreg : ∀ S, Regular L (transfer L q S) (q ∘ subsetLabels S)) :
    sewn ξ L R q e = sewn ζ L R q e := by
  unfold sewn
  apply Finset.sum_congr rfl
  intro S _
  simp [exchange, assignedCurrent_left_ward L q e S hL (hreg S)]

/-- A form of exchange-gauge independence using only intrinsic subset
regularity, without indexing the electron propagators by permutations. -/
theorem sewn_gauge_independent_subsets (ξ ζ : ℂ) (L R : Line) (q e : J → Momentum)
    (hL : L.OnShell) (hreg : ∀ S, SubsetRegular L (transfer L q S) q S) :
    sewn ξ L R q e = sewn ζ L R q e :=
  sewn_gauge_independent ξ ζ L R q e hL (fun S => (hreg S).regular _ _ _ _)

/-- Keep the initial electron, replacing the final detector and momentum. -/
def Line.withFinal (L R : Line) : Line :=
  { L with final := R.final, sink := R.sink }

theorem Line.withFinal_onShell (L R : Line) (hm : L.mass = R.mass)
    (hL : L.OnShell) (hR : R.OnShell) : (L.withFinal R).OnShell :=
  ⟨hL.1, by simpa only [Line.withFinal, hm] using hR.2⟩

/-- The direct minus crossed endpoint pairing for two identical external
fermions. The two line records should have the same mass and charge. The
minus sign implements antisymmetrization of the prepared endpoint state. -/
def sewnAntisym (ξ : ℂ) (L R : Line) (q e : J → Momentum) : ℂ :=
  sewn ξ L R q e - sewn ξ (L.withFinal R) (R.withFinal L) q e

theorem sewnAntisym_swap (ξ : ℂ) (L R : Line) (q e : J → Momentum) :
    sewnAntisym ξ (L.withFinal R) (R.withFinal L) q e = -sewnAntisym ξ L R q e := by
  cases L
  cases R
  simp [sewnAntisym, Line.withFinal, neg_sub]

/-- Identical outgoing detector states give a zero antisymmetrized
amplitude for any incident-photon data. -/
theorem sewnAntisym_repeated_final (ξ : ℂ) (L R : Line) (q e : J → Momentum)
    (hp : L.final = R.final) (hv : L.sink = R.sink) :
    sewnAntisym ξ L R q e = 0 := by
  have h₁ : L.withFinal R = L := by cases L; cases R; simp_all [Line.withFinal]
  have h₂ : R.withFinal L = R := by cases L; cases R; simp_all [Line.withFinal]
  simp [sewnAntisym, h₁, h₂]

/-- Exchanged photon gauge independence for the antisymmetric identical-line
amplitude, assuming regularity of each endpoint pairing. -/
theorem sewnAntisym_gauge_independent (ξ ζ : ℂ) (L R : Line) (q e : J → Momentum)
    (hm : L.mass = R.mass) (hL : L.OnShell) (hR : R.OnShell)
    (hdir : ∀ S, SubsetRegular L (transfer L q S) q S)
    (hcross : ∀ S, SubsetRegular (L.withFinal R) (transfer (L.withFinal R) q S) q S) :
    sewnAntisym ξ L R q e = sewnAntisym ζ L R q e := by
  unfold sewnAntisym
  rw [sewn_gauge_independent_subsets _ _ _ _ _ _ hL hdir,
    sewn_gauge_independent_subsets _ _ _ _ _ _ (L.withFinal_onShell R hm hL hR) hcross]


end
end MarkovScattering.ParticleSewnLine
