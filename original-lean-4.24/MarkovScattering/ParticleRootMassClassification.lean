import MarkovScattering.ParticleRootMassWeak

/-! Classify every forward, momentum-independent, spin-scalar rest block between
the actual doublet ports and their charge-conjugated neutral-flip partners.
The three diagonal charges and the colour swaps are measured on these ports.
The family labels are spectators of these symmetries. -/

namespace MarkovScattering.ParticleRootMass.Classification

open ParticleD5 Matrix

noncomputable section

abbrev Port := {x : ParticleD5.Spinor // weak x.1 = 1}
abbrev Block := Port → Port → Mix

def reading (x : Port) : Fin 3 → ℤ :=
  ![sixElectricCharge x.1,
    (minus (x.1.1 0) : ℤ) - minus (x.1.1 1),
    (minus (x.1.1 1) : ℤ) - minus (x.1.1 2)]

/-- Electric charge and the two diagonal colour differences resolve all eight
weak-doublet endpoints in one matter orientation. -/
theorem readings_separate : ∀ x y : Port, (∀ k, reading x k = reading y k) → x = y := by decide

def swapColour (k : Fin 4) (x : Port) : Port :=
  ⟨changeColour k x.1, by
    unfold changeColour
    split_ifs
    · exact x.2
    · exact (congrArg Prod.snd (counts_reflect k x.1.1)).trans x.2⟩

private theorem swap_involutive : ∀ k x, swapColour k (swapColour k x) = x := by decide

theorem colour_channel : ∀ k x, channel (swapColour k x).1 = channel x.1 := by decide

/-- All ports of the same charged type can be reached with at most one
colour transposition. The fourth possible choice is the identity. -/
theorem colour_orbits : ∀ x y : Port, channel x.1 = channel y.1 ↔ ∃ k, swapColour k x = y := by decide

private theorem represented (c : Channel) : ∃ x : Port, channel x.1 = c := by cases c <;> decide

def representative (c : Channel) : Port := Classical.choose (represented c)

theorem representative_channel (c : Channel) : channel (representative c).1 = c :=
  Classical.choose_spec (represented c)

def chargesConserved (A : Block) : Prop := ∀ x y k i j,
  (reading x k : ℂ) * A x y i j = A x y i j * (reading y k : ℂ)

def colourCovariant (A : Block) : Prop := ∀ k x y,
  A (swapColour k x) (swapColour k y) = A x y

def fourBlocks (F : Channel → Mix) (x y : Port) : Mix :=
  if x = y then F (channel x.1) else 0

theorem off_diagonal_zero {A : Block} (h : chargesConserved A) {x y : Port} (hne : x ≠ y) :
    A x y = 0 := by
  obtain ⟨k,hk⟩ := not_forall.mp (fun he => hne (readings_separate x y he))
  have hd : (reading x k : ℂ) - (reading y k : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hk)
  ext i j
  change A x y i j = 0
  apply (mul_eq_zero.mp (show ((reading x k : ℂ) - (reading y k : ℂ)) * A x y i j = 0 by
    rw [sub_mul, h x y k i j]; ring)).resolve_left hd

theorem form_covariant (F : Channel → Mix) :
    chargesConserved (fourBlocks F) ∧ colourCovariant (fourBlocks F) := by
  constructor
  · intro x y k i j
    by_cases h : x = y
    · subst y
      exact mul_comm _ _
    · simp [fourBlocks,h]
  · intro k x y
    have he : swapColour k x = swapColour k y ↔ x = y :=
      ⟨fun h => by simpa only [swap_involutive] using congrArg (swapColour k) h,
       congrArg (swapColour k)⟩
    simp [fourBlocks,he,colour_channel]

/-- Necessity and sufficiency. The conserved marks remove all inter-port
matrix elements and colour permutations identify all three colour copies.
Four arbitrary complex family blocks are exactly the remaining freedom. -/
theorem four_blocks_iff (A : Block) :
    chargesConserved A ∧ colourCovariant A ↔ ∃! F : Channel → Mix, A = fourBlocks F := by
  constructor
  · rintro ⟨hQ,hC⟩
    let F : Channel → Mix := fun c => A (representative c) (representative c)
    have local_eq (x : Port) : A x x = F (channel x.1) := by
      obtain ⟨k,hk⟩ := (colour_orbits (representative (channel x.1)) x).mp
        (representative_channel _)
      simpa only [hk] using hC k (representative (channel x.1)) (representative (channel x.1))
    have hF : A = fourBlocks F := by
      funext x y
      by_cases h : x = y
      · subst y; simpa [fourBlocks] using local_eq x
      · simpa [fourBlocks,h] using off_diagonal_zero hQ h
    refine ⟨F,hF,?_⟩
    intro G hG
    funext c
    have e := congrFun (congrFun hG (representative c)) (representative c)
    simpa [fourBlocks,representative_channel,F] using e.symm
  · rintro ⟨F,rfl,_⟩
    exact form_covariant F

def weakSwap (x : Port) : Port :=
  ⟨reflect 3 x.1, (congrArg Prod.snd (counts_reflect 3 x.1.1)).trans x.2⟩

def partnerChannel : Channel → Channel
  | .up => .down
  | .down => .up
  | .chargedLepton => .neutralLepton
  | .neutralLepton => .chargedLepton

theorem weak_channel : ∀ x : Port, channel (weakSwap x).1 = partnerChannel (channel x.1) := by decide

/-- Demand that the forward rest masses additionally ignore the *broken*
weak reflection. Exactly two family blocks remain, shared by up/down and
by the two lepton types. Splitting either pair needs weak-sensitive data. -/
theorem weak_blind_iff (F : Channel → Mix) :
    (∀ x : Port, F (channel (weakSwap x).1) = F (channel x.1)) ↔
      F .up = F .down ∧ F .chargedLepton = F .neutralLepton := by
  simp only [weak_channel]
  constructor
  · intro h
    constructor
    · simpa [representative_channel,partnerChannel] using h (representative .down)
    · simpa [representative_channel,partnerChannel] using h (representative .neutralLepton)
  · rintro ⟨hq,hl⟩ x
    cases channel x.1 <;> simp [partnerChannel,hq,hl]

/-- The converse is constructive at the level of stochastic updates. All
allowed matrices in this classification fit one finite quarter-phase clock
on the E8 family-reflection destinations. -/
theorem positive_realization_of_classified (A : Block) (hQ : chargesConserved A)
    (hC : colourCovariant A) :
    ∃ (F : Channel → Mix) (B : ℝ), A = fourBlocks F ∧ 0 < B ∧ ∀ c i j,
      (∀ r, 0 ≤ massRates B (F c) i j r) ∧
      (∑ r, massRates B (F c) i j r) = B ∧
      (∑ r, (massRates B (F c) i j r : ℂ) * FourPhase.phase r) = F c i j := by
  obtain ⟨F,hF,_⟩ := (four_blocks_iff A).mp ⟨hQ,hC⟩
  obtain ⟨B,hB,h⟩ := common_budget F
  exact ⟨F,B,hF,hB,fun c i j => ⟨turnRate_nonneg (h c i j),unmarked_turnRate ..,marked_turnRate ..⟩⟩

end
end MarkovScattering.ParticleRootMass.Classification
