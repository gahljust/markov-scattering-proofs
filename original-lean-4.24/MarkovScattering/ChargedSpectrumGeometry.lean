import MarkovScattering.ChargedSpectrum
import MarkovScattering.RegulatedPlanar

/-! A uniform all-multiplicity word-chain construction for scalar species
whose conserved charges have a four-point-compatible squared-mass law. -/

namespace MarkovScattering.ChargedSpectrum
noncomputable section
open WordGeometry WordPlanarTrees Kinematics Filter Topology

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℝ V] {m : ℕ}
variable (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {μ : G → ℝ}

private def lifted (h : FourPoint μ) : Pairing (V × G) where
  toFun x := {
    toFun := fun y => B x.1 y.1 - h.pairing x.2 y.2
    map_zero' := by simp
    map_add' := by intros; simp; abel }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; abel

/-- Pair data use squared masses of the two legs and of their sum. -/
def invariants (μ : G → ℝ) (p : Fin (m+1) → V) (q : Fin (m+1) → G)
    (i j : Fin (m+1)) : ℝ := 2*(B (p i) (p j) - polar μ (q i) (q j))

/-- Measured channel mass is the mass of the conserved sum of charges. -/
def channel (μ : G → ℝ) (p : Fin (m+1) → V) (q : Fin (m+1) → G) (I : Finset (Fin m)) : ℝ :=
  if h : I.Nonempty then
    let L := Finset.Icc (I.min' h).castSucc (I.max' h).succ
    B (∑ i ∈ L, p i) (∑ i ∈ L, p i) - μ (∑ i ∈ L, q i)
  else 0

private theorem null_sum_pairs {X : Type*} [AddCommGroup X] (b : Pairing X)
    (hb : ∀ x y, b x y = b y x) (p : Fin (m+1) → X) (hn : ∀ i, b (p i) (p i) = 0)
    (L : Finset (Fin (m+1))) :
    b (∑ i ∈ L, p i) (∑ i ∈ L, p i) =
      ∑ ij ∈ (L ×ˢ L).filter (fun ij => ij.1 < ij.2), 2*b (p ij.1) (p ij.2) := by
  let f (i j : Fin (m+1)) := if i < j then b (p i) (p j) else 0
  have entry (i j : Fin (m+1)) : b (p i) (p j) = f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.asymm]
    · subst j; simp [f,hn]
    · simp [f,h,h.asymm,hb (p i) (p j)]
  calc
    _ = ∑ i ∈ L, ∑ j ∈ L, b (p i) (p j) := by
      simp only [map_sum,AddMonoidHom.finset_sum_apply]
      exact Finset.sum_comm
    _ = (∑ i ∈ L, ∑ j ∈ L, f i j) + ∑ i ∈ L, ∑ j ∈ L, f j i := by
      conv_lhs => enter [2,i,2,j]; rw [entry]
      simp_rw [Finset.sum_add_distrib]
    _ = 2 * ∑ i ∈ L, ∑ j ∈ L, f i j := by rw [Finset.sum_comm (f := fun i j => f j i)]; ring
    _ = _ := by
      simp only [Finset.sum_filter,Finset.sum_product,Finset.mul_sum,f]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp

theorem interval_mass (h : FourPoint μ) (symm : ∀ x y, B x y = B y x)
    (p : Fin (m+1) → V) (q : Fin (m+1) → G) (shell : ∀ i, B (p i) (p i) = μ (q i))
    (a b : Fin m) :
    slack (fixed (invariants B μ p q)) (adjacent (invariants B μ p q)) (Finset.Icc a b) =
      B (∑ i ∈ Finset.Icc a.castSucc b.succ, p i) (∑ i ∈ Finset.Icc a.castSucc b.succ, p i) -
        μ (∑ i ∈ Finset.Icc a.castSucc b.succ, q i) := by
  rw [slack_eq_channel_pairs]
  let L := Finset.Icc a.castSucc b.succ
  have hb (x y : V × G) : lifted B h x y = lifted B h y x := by
    change B x.1 y.1 - polar μ x.2 y.2 = B y.1 x.1 - polar μ y.2 x.2
    rw [symm,polar_comm]
  have hn (i : Fin (m+1)) : lifted B h (p i,q i) (p i,q i) = 0 := by
    change B (p i) (p i) - h.pairing (q i) (q i) = 0
    rw [shell,h.diagonal,sub_self]
  have he := (null_sum_pairs (lifted B h) hb (fun i => (p i,q i)) hn L).symm
  change _ = B (∑ i ∈ L, (p i,q i)).1 (∑ i ∈ L, (p i,q i)).1 -
    h.pairing (∑ i ∈ L, (p i,q i)).2 (∑ i ∈ L, (p i,q i)).2 at he
  simpa only [Prod.fst_sum,Prod.snd_sum,h.diagonal] using he

theorem interval_channel (h : FourPoint μ) (symm : ∀ x y, B x y = B y x)
    (p : Fin (m+1) → V) (q : Fin (m+1) → G) (shell : ∀ i, B (p i) (p i) = μ (q i))
    {I : Finset (Fin m)} (hne : I.Nonempty) (hi : Interval I) :
    slack (fixed (invariants B μ p q)) (adjacent (invariants B μ p q)) I = channel B μ p q I := by
  have span : Finset.Icc (I.min' hne) (I.max' hne) = I := by
    ext z
    exact ⟨fun hz => hi _ (I.min'_mem hne) _ (I.max'_mem hne) _ (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2,
      fun hz => Finset.mem_Icc.mpr ⟨I.min'_le _ hz,I.le_max' _ hz⟩⟩
  simpa only [channel,dif_pos hne,span] using interval_mass B h symm p q shell (I.min' hne) (I.max' hne)

theorem closing_shell_slice (hm : 0 < m) (h : FourPoint μ) (symm : ∀ x y, B x y = B y x)
    (p : Fin (m+1) → V) (q : Fin (m+1) → G) (shell : ∀ i, B (p i) (p i) = μ (q i))
    (closing : B (∑ i, p i) (∑ i, p i) = μ (∑ i, q i)) :
    ∑ i, adjacent (invariants B μ p q) i = scale (fixed (invariants B μ p q)) := by
  let a : Fin m := ⟨0,hm⟩
  let b : Fin m := ⟨m-1,by omega⟩
  have hg : Finset.Icc a b = Finset.univ := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_univ,iff_true,Fin.le_iff_val_le_val,a,b]; omega
  have hl : Finset.Icc a.castSucc b.succ = Finset.univ := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_univ,iff_true,Fin.le_iff_val_le_val,
      Fin.coe_castSucc,Fin.val_succ,a,b]; omega
  have he := interval_mass B h symm p q shell a b
  rw [hg,hl,closing,sub_self] at he
  exact sub_eq_zero.mp he

theorem amplitude_congr_on_channels {K : Type*} [Field K] (D F : Finset (Fin m) → K)
    (he : ∀ I, I.Nonempty → Interval I → D I = F I) : amplitude D Finset.univ = amplitude F Finset.univ := by
  apply Finset.sum_congr rfl
  intro t ht
  simp only [diagramWeight_eq_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro I hI
  have hi := ((mem_trees t _).mp ht).channels_intervals (interval_univ m) hI
  rw [he I hi.1 hi.2.1]

/-- On the positive slice the standard first return gives the full ordered
unit-coupling tree amplitude with the species mass of each intermediate line. -/
theorem positive_massive_return (hm : 2 ≤ m) (h : FourPoint μ) (symm : ∀ x y, B x y = B y x)
    (p : Fin (m+1) → V) (q : Fin (m+1) → G) (shell : ∀ i, B (p i) (p i) = μ (q i))
    (closing : B (∑ i, p i) (∑ i, p i) = μ (∑ i, q i))
    (pos : ∀ I ∈ intervalTerms Finset.univ, 0 < fixed (invariants B μ p q) I)
    (interior : InInterior (fixed (invariants B μ p q)) (adjacent (invariants B μ p q))) :
    planarReturn hm _ _ pos (closing_shell_slice B (by omega) h symm p q shell closing) interior =
      1 + scale (fixed (invariants B μ p q))^(m-1) * amplitude (channel B μ p q) Finset.univ := by
  rw [planar_trace_return_eq_tree_amplitude, amplitude_congr_on_channels _ (channel B μ p q)
    (fun _ hn hi => interval_channel B h symm p q shell hn hi)]

/-- The regulated positive chain works at any real off-pole kinematics. -/
theorem off_pole_massive_return (hm : 0 < m) (h : FourPoint μ) (symm : ∀ x y, B x y = B y x)
    (p : Fin (m+1) → V) (q : Fin (m+1) → G) (shell : ∀ i, B (p i) (p i) = μ (q i))
    (hn : ∀ I, I.Nonempty → I ≠ Finset.univ → Interval I → channel B μ p q I ≠ 0) :
    Tendsto (RegulatedPlanar.measured (slack (fixed (invariants B μ p q)) (adjacent (invariants B μ p q))))
      (𝓝[>] (0:ℝ)) (𝓝 (amplitude (fun I => (channel B μ p q I : ℂ)) Finset.univ)) := by
  let D := slack (fixed (invariants B μ p q)) (adjacent (invariants B μ p q))
  have he (I : Finset (Fin m)) (hne : I.Nonempty) (hi : Interval I) : D I = channel B μ p q I :=
    interval_channel B h symm p q shell hne hi
  rw [← amplitude_congr_on_channels (fun I => (D I : ℂ)) (fun I => (channel B μ p q I : ℂ))
    (fun I hne hi => congrArg Complex.ofReal (he I hne hi))]
  exact RegulatedPlanar.measured_limit hm D (slack_additive _ _) (fun I hne hp hi => he I hne hi ▸ hn I hne hp hi)

end
end MarkovScattering.ChargedSpectrum
