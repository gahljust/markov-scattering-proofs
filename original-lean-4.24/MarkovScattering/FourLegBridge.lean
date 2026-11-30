import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import MarkovScattering.PlanarTrace
import MarkovScattering.HeavyExchange

/-! # The actual four-leg word trace in Møller coordinates -/

namespace MarkovScattering.FourLegBridge

open WordChain WordGeometry FiniteReturn
open scoped BigOperators

noncomputable section

/-- The three Møller labels are exactly the proper words on two gap labels. -/
def word : MollerChain.State → WordChain.State 2
  | .empty => WordChain.root (by decide)
  | .word1 => ⟨[0], by simp, by decide⟩
  | .word2 => ⟨[1], by simp, by decide⟩

private theorem word_bijective : Function.Bijective word := by
  constructor
  · intro a b h
    cases a <;> cases b <;> first | rfl | contradiction
  · rintro ⟨l, hn, hl⟩
    cases l with
    | nil => exact ⟨.empty, rfl⟩
    | cons a l =>
      cases l with
      | nil =>
        fin_cases a
        · exact ⟨.word1, rfl⟩
        · exact ⟨.word2, rfl⟩
      | cons b l => simp at hl; omega

def stateEquiv : MollerChain.State ≃ WordChain.State 2 :=
  Equiv.ofBijective word word_bijective

theorem window_eq_univ :
    WordChain.window (by decide : 0 < 2) = Finset.univ := by
  ext w
  obtain ⟨a, rfl⟩ := word_bijective.2 w
  cases a <;> simp [word, WordChain.window, WordChain.leaf]

/-- There are no hidden states in this multiplicity. The genuine positive-time trace
is an identity on kernels, including the original holding probabilities. -/
theorem traceKernel_eq_kernel (M : RootedChain (WordChain.State 2))
    (a b : WordChain.window (by decide : 0 < 2)) :
    M.traceKernel _ a b = M.P a.val b.val := by
  classical
  unfold RootedChain.traceKernel
  have hh (w : WordChain.State 2) :
      M.hitting (WordChain.window (by decide : 0 < 2)) w b = if w = b.val then 1 else 0 :=
    M.hitting_visible _ _ (by rw [window_eq_univ]; simp) b
  simp only [hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def traceStateEquiv : MollerChain.State ≃ WordChain.window (by decide : 0 < 2) where
  toFun a := ⟨word a, by rw [window_eq_univ]; simp⟩
  invFun a := stateEquiv.symm a.val
  left_inv a := stateEquiv.symm_apply_apply a
  right_inv a := Subtype.ext (stateEquiv.apply_symm_apply a.val)

/-- Matching singleton slacks and an arbitrary scale matches every transition. -/
theorem kernel_eq_freeScale (D : Finset (Fin 2) → ℝ) (y₁ y₂ C : ℝ)
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (a b : MollerChain.State) :
    WordChain.kernel D C (word a) (word b) = HeavyExchange.QC y₁ y₂ C a b := by
  classical
  cases a <;> cases b
  all_goals first
    | rw [WordChain.kernel_hold, WordChain.moves_sum]
      norm_num [word, WordChain.root, WordChain.eraseRate, WordChain.letters, h₁, h₂, HeavyExchange.QC]
    | rw [WordChain.kernel_append D _ (by decide)]
      norm_num [WordChain.appendRate, HeavyExchange.QC]
    | rw [WordChain.kernel_erase D _ (by decide)]
      norm_num [word, WordChain.eraseRate, WordChain.letters, h₁, h₂, HeavyExchange.QC]
    | rw [WordChain.kernel_off_edge D _ (by decide) (by decide) (by decide)]
      rfl

theorem kernel_eq (D : Finset (Fin 2) → ℝ) (y₁ y₂ : ℝ)
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (a b : MollerChain.State) :
    WordChain.kernel D (y₁ + y₂) (word a) (word b) = MollerChain.Q y₁ y₂ a b := by
  rw [kernel_eq_freeScale D y₁ y₂ _ h₁ h₂, HeavyExchange.QC_self]

theorem mass_eq (D : Finset (Fin 2) → ℝ) (y₁ y₂ : ℝ)
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (a : MollerChain.State) :
    WordChain.mass D (y₁ + y₂) (word a) = MollerChain.weight y₁ y₂ a := by
  cases a <;> simp [word, WordChain.mass, WordChain.root, orderWeight, h₁, h₂,
    MollerChain.weight, div_eq_mul_inv]

theorem wordModel_trace_eq (D : Finset (Fin 2) → ℝ) (y₁ y₂ : ℝ)
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂)
    (hp : WordChain.PositiveSlacks D (y₁ + y₂))
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ y₁ + y₂)
    (a b : MollerChain.State) :
    (wordModel (by decide) D (y₁ + y₂) hp hu).traceKernel _
      (traceStateEquiv a) (traceStateEquiv b) = MollerChain.Q y₁ y₂ a b := by
  rw [traceKernel_eq_kernel]
  exact kernel_eq D y₁ y₂ h₁ h₂ a b

theorem mass_sum_eq (D : Finset (Fin 2) → ℝ) {y₁ y₂ : ℝ}
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (hp : 0 < y₁ * y₂) :
    (∑ w : WordChain.State 2, WordChain.mass D (y₁ + y₂) w) = MollerChain.T y₁ y₂ := by
  have hs := Fintype.sum_equiv stateEquiv
    (MollerChain.weight y₁ y₂) (WordChain.mass D (y₁ + y₂))
    (fun a => (mass_eq D y₁ y₂ h₁ h₂ a).symm)
  rw [← hs, MollerChain.sum_state]
  simp only [MollerChain.weight, MollerChain.T]
  have h₁' : y₁ ≠ 0 := fun h => by rw [h, zero_mul] at hp; linarith
  have h₂' : y₂ ≠ 0 := fun h => by rw [h, mul_zero] at hp; linarith
  field_simp [h₁', h₂']
  ring

/-- The stationary measure normalized over the actual trace window is the same law. -/
theorem normalized_trace_mass_eq (D : Finset (Fin 2) → ℝ) {y₁ y₂ : ℝ}
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (hp : 0 < y₁ * y₂) (a : MollerChain.State) :
    WordChain.mass D (y₁ + y₂) (traceStateEquiv a).val /
        (∑ w ∈ WordChain.window (by decide : 0 < 2), WordChain.mass D (y₁ + y₂) w) =
      MollerChain.mu y₁ y₂ a := by
  change WordChain.mass D (y₁ + y₂) (word a) / _ = _
  rw [window_eq_univ, mass_sum_eq D h₁ h₂ hp]
  rw [mass_eq D y₁ y₂ h₁ h₂]
  rfl

theorem wordTraceReturn_eq_moller (D : Finset (Fin 2) → ℝ) {y₁ y₂ : ℝ}
    (h₁ : D {0} = y₁) (h₂ : D {1} = y₂) (hm : 0 < y₁ * y₂)
    (hp : WordChain.PositiveSlacks D (y₁ + y₂))
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ y₁ + y₂) :
    wordTraceReturn (by decide) D (y₁ + y₂) hp hu = MollerChain.T y₁ y₂ := by
  let M := wordModel (by decide) D (y₁ + y₂) hp hu
  have h := M.trace_expectedFirstReturn (WordChain.window (by decide))
    (WordChain.root_mem_window (by decide))
  change wordTraceReturn (by decide) D (y₁ + y₂) hp hu =
    (∑ w ∈ WordChain.window (by decide : 0 < 2), WordChain.mass D (y₁ + y₂) w) /
      WordChain.mass D (y₁ + y₂) (WordChain.root (by decide)) at h
  rw [WordChain.mass_root, div_one, window_eq_univ, mass_sum_eq D h₁ h₂ hm] at h
  exact h

def channelCoordinates (y₁ y₂ : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then y₁ else y₂

theorem intervalTerms_eq :
    intervalTerms (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by
  classical
  ext I
  rw [mem_intervalTerms, Finset.mem_singleton]
  constructor
  · intro h
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_card (Finset.subset_univ I)
    simpa using le_antisymm (show I.card ≤ 2 by simpa using hle) h.2.1
  · rintro rfl
    exact ⟨Finset.Subset.rfl, by decide, interval_univ 2⟩

theorem scale_eq (c : Finset (Fin 2) → ℝ) : scale c = c Finset.univ := by
  simp [scale, intervalTerms_eq]

theorem coordinates_sum (y₁ y₂ : ℝ) : ∑ i, channelCoordinates y₁ y₂ i = y₁ + y₂ := by
  simp [Fin.sum_univ_two, channelCoordinates]

/-- The affine chart of the positive word slice, with channel order (t,u). -/
theorem physical_affine_chart (s t u : ℝ) (hstu : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    let c : Finset (Fin 2) → ℝ := fun _ => s
    let y := channelCoordinates (-t) (-u)
    y ∈ slice c ∧ InInterior c y ∧
      ∀ a b, affineKernel c y (word a) (word b) = MollerChain.Q (-t) (-u) a b := by
  dsimp only
  let c : Finset (Fin 2) → ℝ := fun _ => s
  let y := channelCoordinates (-t) (-u)
  have hs : scale c = (-t) + (-u) := by rw [scale_eq]; dsimp [c]; linarith
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i, y i) = scale c
    rw [coordinates_sum, hs]
  · intro S hS hne _
    have hc : S.card = 1 := by
      have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      have hpos := Finset.card_pos.mpr hS
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    rw [slack_singleton]
    fin_cases a <;> simp [channelCoordinates, ht, hu]
  · intro a b
    rw [affineKernel_apply, hs]
    apply kernel_eq <;> simp [channelCoordinates]

private theorem physical_interval_weights_pos (s t u : ℝ)
    (hstu : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    ∀ I ∈ intervalTerms Finset.univ, 0 < (fun _ : Finset (Fin 2) => s) I := by
  intro I hI
  dsimp
  linarith

/-- The physical slice with C=s and slacks -t,-u gives the actual Møller trace
and its return, in the original observed-step clock. -/
theorem physical_trace (s t u : ℝ) (hstu : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    let c : Finset (Fin 2) → ℝ := fun _ => s
    let y := channelCoordinates (-t) (-u)
    let hc := physical_interval_weights_pos s t u hstu ht hu
    let hchart := physical_affine_chart s t u hstu ht hu
    let hy : (∑ i, y i) = scale c := hchart.1
    let hi : InInterior c y := hchart.2.1
    let hp := positiveSlacks c y (by decide) hc hi
    let hupper := fun S (_ : S.Nonempty) (_ : S ≠ Finset.univ) =>
      slack_upper_of_region c y (by decide) (fun I hI => (hc I hI).le) hy hi.inRegion S
    (∀ a b, (wordModel (by decide) (slack c y) (scale c) hp hupper).traceKernel _
      (traceStateEquiv a) (traceStateEquiv b) = MollerChain.Q (-t) (-u) a b) ∧
      planarReturn (by decide) c y hc hy hi - 1 = s ^ 2 / (t * u) := by
  dsimp only
  let c : Finset (Fin 2) → ℝ := fun _ => s
  let y := channelCoordinates (-t) (-u)
  have hs : scale c = (-t) + (-u) := by rw [scale_eq]; dsimp [c]; linarith
  have h₁ : slack c y {0} = -t := by simp [y, channelCoordinates]
  have h₂ : slack c y {1} = -u := by simp [y, channelCoordinates]
  have hm : 0 < (-t) * (-u) := mul_pos (neg_pos.mpr ht) (neg_pos.mpr hu)
  constructor
  · intro a b
    rw [traceKernel_eq_kernel]
    change WordChain.kernel (slack c y) (scale c) (word a) (word b) = _
    rw [hs]
    exact kernel_eq (slack c y) (-t) (-u) h₁ h₂ a b
  · unfold planarReturn
    have h (C : ℝ) (hC : C = (-t) + (-u)) (hp : WordChain.PositiveSlacks (slack c y) C)
        (hupper : ∀ S, S.Nonempty → S ≠ Finset.univ → slack c y S ≤ C) :
        wordTraceReturn (by decide) (slack c y) C hp hupper - 1 = s ^ 2 / (t * u) := by
      subst C
      rw [wordTraceReturn_eq_moller (slack c y) h₁ h₂ hm hp hupper]
      exact (MollerChain.physical s t u hstu ht hu).2.2.2
    exact h (scale c) hs _ _

/-- The positive four-leg host in the physical (s,t,u) chart. -/
def physicalModel (s t u : ℝ) (hstu : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    RootedChain (WordChain.State 2) :=
  let c : Finset (Fin 2) → ℝ := fun _ => s
  let y := channelCoordinates (-t) (-u)
  let hc := physical_interval_weights_pos s t u hstu ht hu
  let hchart := physical_affine_chart s t u hstu ht hu
  wordModel (by decide) (slack c y) (scale c) (positiveSlacks c y (by decide) hc hchart.2.1)
    (fun S _ _ => slack_upper_of_region c y (by decide) (fun I hI => (hc I hI).le)
      hchart.1 hchart.2.1.inRegion S)

/-- The actual labeled positive-time trace of the physical four-leg word model. -/
def physicalTraceKernel (s t u : ℝ) (hstu : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    MollerChain.State → MollerChain.State → ℝ :=
  fun a b => (physicalModel s t u hstu ht hu).traceKernel _ (traceStateEquiv a) (traceStateEquiv b)

/-- The mean first return measured on the original trace window. -/
def physicalTraceReturn (s t u : ℝ) (hstu : s + t + u = 0) (ht : t < 0) (hu : u < 0) : ℝ :=
  expectedFirstReturn ((physicalModel s t u hstu ht hu).traceKernel _) (traceStateEquiv .empty)

theorem physicalTraceKernel_eq (s t u : ℝ) (hstu : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    physicalTraceKernel s t u hstu ht hu = MollerChain.Q (-t) (-u) := by
  funext a b
  exact (physical_trace s t u hstu ht hu).1 a b

theorem physicalTraceReturn_sub_one (s t u : ℝ) (hstu : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    physicalTraceReturn s t u hstu ht hu - 1 = s ^ 2 / (t * u) :=
  (physical_trace s t u hstu ht hu).2

end
end MarkovScattering.FourLegBridge
