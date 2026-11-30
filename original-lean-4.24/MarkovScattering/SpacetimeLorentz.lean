import MarkovScattering.SpacetimeCycle
import MarkovScattering.SpacetimeVelocityJump

/-!
# The 3+1 observer shell for axial velocity-jump charts

A spatial tilt specifies an axial chart by its direction and its magnitude. The
reduced chain in that chart is the two-phase uniform axial cosine generator. Its
positive eigenvalue criterion therefore defines a shell in energy and three
momentum coordinates. This shell is preserved by boosts in any unit direction.
-/

namespace MarkovScattering.Spacetime

noncomputable section

structure SpatialVector where
  x : ℝ
  y : ℝ
  z : ℝ

def SpatialVector.square (p : SpatialVector) : ℝ := p.x ^ 2 + p.y ^ 2 + p.z ^ 2

def SpatialVector.dot (p u : SpatialVector) : ℝ := p.x * u.x + p.y * u.y + p.z * u.z

structure EnergyMomentum where
  energy : ℝ
  momentum : SpatialVector

def EnergyMomentum.square (p : EnergyMomentum) : ℝ := p.energy ^ 2 - p.momentum.square

/-- The spatial momentum selects the axis and magnitude of the reduced generator. -/
def HasAxialVelocityJumpEigenpair (γ : ℝ) (p : EnergyMomentum) : Prop :=
  ∃ f : AxialObservable,
    IsPositiveAxialEigenpair γ (Real.sqrt p.momentum.square) p.energy f

/-- The observer's axial chart reads exactly the future mass shell in 3+1. -/
theorem velocityJump_iff_future_shell {γ : ℝ} (hγ : 0 < γ) (p : EnergyMomentum) :
    HasAxialVelocityJumpEigenpair γ p ↔ 0 < p.energy ∧ p.square = γ ^ 2 := by
  unfold HasAxialVelocityJumpEigenpair
  rw [axialPositiveEigenpair_iff_minkowski hγ, Real.sq_sqrt]
  · rfl
  · unfold SpatialVector.square
    positivity

/-- A Cartesian boost along u. The component of momentum parallel to u is
boosted together with energy. The orthogonal component is fixed. -/
def directionalBoost (s : ℝ) (u : SpatialVector) (p : EnergyMomentum) : EnergyMomentum :=
  let d := p.momentum.dot u
  let delta := (Real.cosh s - 1) * d + Real.sinh s * p.energy
  ⟨(cycleBoost s (p.energy, d)).1,
    ⟨p.momentum.x + delta * u.x, p.momentum.y + delta * u.y, p.momentum.z + delta * u.z⟩⟩

private theorem spatialDot_sq_le {p u : SpatialVector} (hu : u.square = 1) :
    (p.dot u) ^ 2 ≤ p.square := by
  have hcross : p.square * u.square - (p.dot u) ^ 2 =
      (p.x * u.y - p.y * u.x) ^ 2 + (p.x * u.z - p.z * u.x) ^ 2 +
        (p.y * u.z - p.z * u.y) ^ 2 := by
    unfold SpatialVector.square SpatialVector.dot
    ring
  rw [hu, mul_one] at hcross
  nlinarith only [hcross, sq_nonneg (p.x * u.y - p.y * u.x),
    sq_nonneg (p.x * u.z - p.z * u.x), sq_nonneg (p.y * u.z - p.z * u.y)]

/-- The boost preserves the Minkowski square of every energy-momentum vector. -/
theorem directionalBoost_preserves_square (s : ℝ) {u : SpatialVector} (hu : u.square = 1)
    (p : EnergyMomentum) : (directionalBoost s u p).square = p.square := by
  let d := p.momentum.dot u
  let delta := (Real.cosh s - 1) * d + Real.sinh s * p.energy
  have hp : (directionalBoost s u p).momentum.square =
      p.momentum.square + 2 * delta * d + delta ^ 2 * u.square := by
    change (p.momentum.x + delta * u.x) ^ 2 + (p.momentum.y + delta * u.y) ^ 2 +
        (p.momentum.z + delta * u.z) ^ 2 =
      p.momentum.square + 2 * delta * d + delta ^ 2 * u.square
    dsimp only [d, SpatialVector.square, SpatialVector.dot]
    ring
  rw [hu, mul_one] at hp
  have hdelta : 2 * delta * d + delta ^ 2 = (cycleBoost s (p.energy, d)).2 ^ 2 - d ^ 2 := by
    dsimp only [delta, cycleBoost]
    ring
  have hb := cycleBoost_preserves_square s (p.energy, d)
  unfold cycleMinkowskiSquare at hb
  unfold EnergyMomentum.square
  rw [hp]
  have h := congrArg (fun x : ℝ => p.momentum.square + x) hdelta
  change (cycleBoost s (p.energy, d)).1 ^ 2 -
      (p.momentum.square + 2 * delta * d + delta ^ 2) = _
  linarith only [h, hb]

private theorem directionalBoost_energy_pos {s : ℝ} {u : SpatialVector} (hu : u.square = 1)
    {p : EnergyMomentum} (hp : 0 < p.energy) (hM : 0 < p.square) :
    0 < (directionalBoost s u p).energy := by
  let d := p.momentum.dot u
  have hd2 : d ^ 2 ≤ p.momentum.square := spatialDot_sq_le hu
  have hd : |d| < p.energy := by
    rw [← sq_lt_sq₀ (abs_nonneg d) hp.le, sq_abs]
    change 0 < p.energy ^ 2 - p.momentum.square at hM
    linarith only [hd2, hM]
  have hplus : 0 < p.energy + d := by linarith only [(abs_lt.mp hd).1]
  have hminus : 0 < p.energy - d := by linarith only [(abs_lt.mp hd).2]
  change 0 < p.energy * Real.cosh s + d * Real.sinh s
  have hform : p.energy * Real.cosh s + d * Real.sinh s =
      ((p.energy + d) * Real.exp s + (p.energy - d) * Real.exp (-s)) / 2 := by
    rw [← Real.cosh_add_sinh, ← Real.cosh_sub_sinh]
    ring
  rw [hform]
  exact half_pos (add_pos (mul_pos hplus (Real.exp_pos _)) (mul_pos hminus (Real.exp_pos _)))

/-- Boosting the observer's momentum produces another realizable positive
eigenvalue of the two-phase generator in the new axial chart. -/
theorem directionalBoost_preserves_velocityJump {γ : ℝ} (hγ : 0 < γ)
    (s : ℝ) {u : SpatialVector} (hu : u.square = 1) (p : EnergyMomentum)
    (hp : HasAxialVelocityJumpEigenpair γ p) :
    HasAxialVelocityJumpEigenpair γ (directionalBoost s u p) := by
  rw [velocityJump_iff_future_shell hγ] at hp ⊢
  refine ⟨directionalBoost_energy_pos hu hp.1 ?_, ?_⟩
  · rw [hp.2]
    exact sq_pos_of_pos hγ
  · rw [directionalBoost_preserves_square s hu p, hp.2]

end

end MarkovScattering.Spacetime
