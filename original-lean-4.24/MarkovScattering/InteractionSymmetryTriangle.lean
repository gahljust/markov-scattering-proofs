import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three irreducible channels of two standard doublets of the nonabelian
dihedral symmetry of a triangle, with explicit rational intertwiners. -/

namespace MarkovScattering.InteractionSymmetry

noncomputable section

abbrev Doublet := ℝ × ℝ

def rotation (x : Doublet) : Doublet := (-x.2, x.1 - x.2)
def reflection (x : Doublet) : Doublet := (x.2, x.1)

def e₁ : Doublet := (1, 0)
def e₂ : Doublet := (0, 1)

theorem triangle_relations (x : Doublet) :
    rotation (rotation (rotation x)) = x ∧ reflection (reflection x) = x ∧
      reflection (rotation (reflection x)) = rotation (rotation x) := by
  rcases x with ⟨a,b⟩
  constructor
  · apply Prod.ext <;> simp [rotation]; ring
  · constructor
    · rfl
    · apply Prod.ext <;> simp [rotation, reflection]; ring

theorem triangle_nonabelian : rotation (reflection e₁) ≠ reflection (rotation e₁) := by
  intro h
  have h' := congrArg Prod.fst h
  norm_num [rotation, reflection, e₁] at h'

structure Bilinear where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Bilinear.eval (B : Bilinear) (x y : Doublet) : ℝ :=
  B.a*x.1*y.1+B.b*x.1*y.2+B.c*x.2*y.1+B.d*x.2*y.2

def rotateInvariant (B : Bilinear) : Prop :=
  ∀ x y, B.eval (rotation x) (rotation y) = B.eval x y

def reflectWith (ε : ℝ) (B : Bilinear) : Prop :=
  ∀ x y, B.eval (reflection x) (reflection y) = ε * B.eval x y

def trivialTensor (x y : Doublet) : ℝ :=
  x.1*y.1+x.2*y.2-(x.1*y.2+x.2*y.1)/2

def signTensor (x y : Doublet) : ℝ := x.1*y.2-x.2*y.1

def doubletTensor (x y : Doublet) : Doublet :=
  (x.1*y.1-x.1*y.2-x.2*y.1, x.2*y.2-x.1*y.2-x.2*y.1)

/-- The trivial channel has one coupling, measured on the first basis pair. -/
theorem trivial_channel (B : Bilinear) : rotateInvariant B ∧ reflectWith 1 B ↔
    ∀ x y, B.eval x y = B.eval e₁ e₁ * trivialTensor x y := by
  constructor
  · rintro ⟨hr, hs⟩ x y
    have h₁ := hr e₁ e₁
    have h₂ := hr e₁ e₂
    have h₃ := hs e₁ e₂
    norm_num [Bilinear.eval, rotation, reflection, e₁, e₂] at h₁ h₂ h₃
    have hb : B.b = -B.a/2 := by linarith
    have hc : B.c = -B.a/2 := by linarith
    simp only [Bilinear.eval, e₁, trivialTensor]
    rw [hb, hc, h₁]
    ring
  · intro h
    constructor
    · intro x y
      rw [h (rotation x) (rotation y), h x y]
      unfold rotation trivialTensor
      ring
    · intro x y
      rw [h (reflection x) (reflection y), h x y]
      unfold reflection trivialTensor
      ring

/-- The alternating sign channel has one coupling, measured on a mixed basis pair. -/
theorem sign_channel (B : Bilinear) : rotateInvariant B ∧ reflectWith (-1) B ↔
    ∀ x y, B.eval x y = B.eval e₁ e₂ * signTensor x y := by
  constructor
  · rintro ⟨hr, hs⟩ x y
    have h₁ := hr e₁ e₁
    have h₂ := hs e₁ e₁
    have h₃ := hs e₁ e₂
    norm_num [Bilinear.eval, rotation, reflection, e₁, e₂] at h₁ h₂ h₃
    have ha : B.a = 0 := by linarith
    have hd : B.d = 0 := by linarith
    simp only [Bilinear.eval, e₁, e₂, signTensor]
    rw [ha, hd, h₃]
    ring
  · intro h
    constructor
    · intro x y
      rw [h (rotation x) (rotation y), h x y]
      unfold rotation signTensor
      ring
    · intro x y
      rw [h (reflection x) (reflection y), h x y]
      unfold reflection signTensor
      ring

def vectorEval (B C : Bilinear) (x y : Doublet) : Doublet := (B.eval x y, C.eval x y)

def vectorCovariant (B C : Bilinear) : Prop :=
  (∀ x y, vectorEval B C (rotation x) (rotation y) = rotation (vectorEval B C x y)) ∧
  (∀ x y, vectorEval B C (reflection x) (reflection y) = reflection (vectorEval B C x y))

/-- The standard doublet channel has one coupling, measured on the first basis pair. -/
theorem doublet_channel (B C : Bilinear) : vectorCovariant B C ↔
    ∀ x y, vectorEval B C x y =
      (B.eval e₁ e₁ * (doubletTensor x y).1, B.eval e₁ e₁ * (doubletTensor x y).2) := by
  constructor
  · rintro ⟨hr, hs⟩ x y
    have h₁ := congrArg Prod.fst (hs e₁ e₁)
    have h₂ := congrArg Prod.fst (hs e₁ e₂)
    have h₃ := congrArg Prod.fst (hs e₂ e₁)
    have h₄ := congrArg Prod.fst (hs e₂ e₂)
    have r₁ := congrArg Prod.fst (hr e₁ e₁)
    have r₂ := congrArg Prod.fst (hr e₂ e₂)
    have r₃ := congrArg Prod.snd (hr e₁ e₂)
    have r₄ := congrArg Prod.snd (hr e₂ e₁)
    norm_num [vectorEval, Bilinear.eval, rotation, reflection, e₁, e₂] at h₁ h₂ h₃ h₄ r₁ r₂ r₃ r₄
    have hBa : B.d = 0 := by linarith
    have hBb : B.b = -B.a := by linarith
    have hBc : B.c = -B.a := by linarith
    have hCa : C.a = 0 := by linarith
    have hCb : C.b = -B.a := by linarith
    have hCc : C.c = -B.a := by linarith
    have hCd : C.d = B.a := by linarith
    apply Prod.ext <;>
      simp [vectorEval, Bilinear.eval, doubletTensor, e₁, hBa, hBb, hBc, hCa, hCb, hCc, hCd] <;>
      ring
  · intro h
    constructor
    · intro x y
      rw [h (rotation x) (rotation y), h x y]
      apply Prod.ext <;> simp [rotation, doubletTensor] <;> ring
    · intro x y
      rw [h (reflection x) (reflection y), h x y]
      apply Prod.ext <;> dsimp [reflection, doubletTensor] <;> ring

/-- Four independent coefficients of the tensor product of two doublets. -/
abbrev PairTensor := ℝ × ℝ × ℝ × ℝ
abbrev ChannelVector := ℝ × ℝ × Doublet

def pureTensor (x y : Doublet) : PairTensor :=
  (x.1*y.1,x.1*y.2,x.2*y.1,x.2*y.2)

def tensorRotation (x : PairTensor) : PairTensor :=
  (x.2.2.2, x.2.2.2-x.2.2.1, x.2.2.2-x.2.1, x.1-x.2.1-x.2.2.1+x.2.2.2)

def tensorReflection (x : PairTensor) : PairTensor :=
  (x.2.2.2,x.2.2.1,x.2.1,x.1)

def splitChannels (x : PairTensor) : ChannelVector :=
  (x.1+x.2.2.2-(x.2.1+x.2.2.1)/2, x.2.1-x.2.2.1,
    x.1-x.2.1-x.2.2.1, x.2.2.2-x.2.1-x.2.2.1)

def joinChannels (z : ChannelVector) : PairTensor :=
  let d := 2 * (z.1-z.2.2.1-z.2.2.2)/3
  (z.2.2.1+d,(d+z.2.1)/2,(d-z.2.1)/2,z.2.2.2+d)

/-- Exact direct sum into the trivial, sign, and standard channels. -/
def channelCoordinates : PairTensor ≃ ChannelVector where
  toFun := splitChannels
  invFun := joinChannels
  left_inv x := by
    rcases x with ⟨a,b,c,d⟩
    simp [splitChannels, joinChannels]
    repeat' constructor
    all_goals ring
  right_inv z := by
    rcases z with ⟨a,b,c,d⟩
    simp [splitChannels, joinChannels]
    repeat' constructor
    all_goals ring

theorem pureTensor_rotation (x y : Doublet) :
    pureTensor (rotation x) (rotation y) = tensorRotation (pureTensor x y) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [pureTensor, rotation, tensorRotation]
  repeat' constructor
  all_goals ring

theorem pureTensor_reflection (x y : Doublet) :
    pureTensor (reflection x) (reflection y) = tensorReflection (pureTensor x y) := rfl

theorem split_pureTensor (x y : Doublet) :
    splitChannels (pureTensor x y) = (trivialTensor x y, signTensor x y, doubletTensor x y) := rfl

theorem rotation_split (t : PairTensor) :
    splitChannels (tensorRotation t) =
      ((splitChannels t).1, (splitChannels t).2.1, rotation (splitChannels t).2.2) := by
  rcases t with ⟨a,b,c,d⟩
  simp [rotation, splitChannels, tensorRotation]
  repeat' constructor
  all_goals ring

theorem reflection_split (t : PairTensor) :
    splitChannels (tensorReflection t) =
      ((splitChannels t).1, -(splitChannels t).2.1, reflection (splitChannels t).2.2) := by
  rcases t with ⟨a,b,c,d⟩
  simp [reflection, splitChannels, tensorReflection]
  repeat' constructor
  all_goals ring

/-- The standard channel has no real one-dimensional rotation subrepresentation. -/
theorem standard_no_real_eigenvector (x : Doublet) (l : ℝ)
    (h : rotation x = (l*x.1, l*x.2)) : x = 0 := by
  rcases x with ⟨a,b⟩
  have h₁ : -b = l*a := congrArg Prod.fst h
  have h₂ : a-b = l*b := congrArg Prod.snd h
  have ha : a = (l+1)*b := by linarith
  have hz : (l^2+l+1)*b = 0 := by
    calc
      _ = l*((l+1)*b)+b := by ring
      _ = 0 := by rw [← ha, ← h₁]; ring
  have hp : 0 < l^2+l+1 := by nlinarith [sq_nonneg (l+1/2)]
  have hb := (mul_eq_zero.mp hz).resolve_left hp.ne'
  apply Prod.ext
  · change a = 0
    rw [ha, hb, mul_zero]
  · exact hb

/-- A general bilinear interaction with outputs in the three symmetry channels. -/
structure Interaction where
  trivial : Bilinear
  sign : Bilinear
  first : Bilinear
  second : Bilinear

def Interaction.covariant (I : Interaction) : Prop :=
  (rotateInvariant I.trivial ∧ reflectWith 1 I.trivial) ∧
    (rotateInvariant I.sign ∧ reflectWith (-1) I.sign) ∧ vectorCovariant I.first I.second

def Interaction.couplings (I : Interaction) : ℝ × ℝ × ℝ :=
  (I.trivial.eval e₁ e₁, I.sign.eval e₁ e₂, I.first.eval e₁ e₁)

def Interaction.eval (I : Interaction) (x y : Doublet) : ChannelVector :=
  (I.trivial.eval x y, I.sign.eval x y, I.first.eval x y, I.second.eval x y)

def channelScaling (g : ℝ × ℝ × ℝ) (z : ChannelVector) : ChannelVector :=
  (g.1*z.1, g.2.1*z.2.1, g.2.2*z.2.2.1, g.2.2*z.2.2.2)

/-- The observable basis couplings together with symmetry determine the full
interaction at every pair of real inputs. -/
theorem Interaction.eval_eq_channelScaling (I : Interaction) (h : I.covariant) (x y : Doublet) :
    I.eval x y = channelScaling I.couplings (splitChannels (pureTensor x y)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [split_pureTensor]
  unfold Interaction.eval channelScaling Interaction.couplings
  rw [(trivial_channel I.trivial).mp h₁ x y, (sign_channel I.sign).mp h₂ x y]
  congr 2
  exact (doublet_channel I.first I.second).mp h₃ x y

/-- Identical doublet inputs cannot enter the sign channel. -/
theorem Interaction.sign_identical_zero (I : Interaction) (h : I.covariant) (x : Doublet) :
    I.sign.eval x x = 0 := by
  rw [(sign_channel I.sign).mp h.2.1]
  unfold signTensor
  ring

/-- Every triple of real couplings is compatible with the same symmetry. -/
def Interaction.ofCouplings (g : ℝ × ℝ × ℝ) : Interaction :=
  ⟨⟨g.1,-g.1/2,-g.1/2,g.1⟩, ⟨0,g.2.1,-g.2.1,0⟩,
   ⟨g.2.2,-g.2.2,-g.2.2,0⟩, ⟨0,-g.2.2,-g.2.2,g.2.2⟩⟩

theorem Interaction.ofCouplings_couplings (g : ℝ × ℝ × ℝ) :
    (ofCouplings g).couplings = g := by
  rcases g with ⟨a,b,c⟩
  simp [ofCouplings, couplings, Bilinear.eval, e₁, e₂]

theorem Interaction.ofCouplings_covariant (g : ℝ × ℝ × ℝ) :
    (ofCouplings g).covariant := by
  refine ⟨(trivial_channel _).mpr ?_, (sign_channel _).mpr ?_, (doublet_channel _ _).mpr ?_⟩
  · intro x y
    simp [ofCouplings, Bilinear.eval, e₁, trivialTensor]
    ring
  · intro x y
    simp [ofCouplings, Bilinear.eval, e₁, e₂, signTensor]
    ring
  · intro x y
    apply Prod.ext <;> simp [ofCouplings, vectorEval, Bilinear.eval, e₁, doubletTensor] <;> ring

end
end MarkovScattering.InteractionSymmetry
