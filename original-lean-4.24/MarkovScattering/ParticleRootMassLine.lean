import MarkovScattering.ParticleRootMassSpin
import MarkovScattering.ParticleRootMassNeutral
import MarkovScattering.ParticlePhotonWeyl

/-! End-to-end identification for the charged-matter single-line tree class.
Two family transition probabilities, a rest-event clock, a root charge sign,
the doublet vacuum calibration and two vector pole masses fix all the readouts.
Directed photon momenta, polarizations and external spin preparations are the
experimental settings. -/

namespace MarkovScattering.ParticleRootMass

open ParticleDiracLine Matrix ParticleSpecies.Bosons
open scoped BigOperators

noncomputable section

structure LineReadings where
  restClock : ℝ
  swap01 : ℝ
  swap02 : ℝ
  charge : ℝ
  radius : ℝ
  wSquare : ℝ
  zSquare : ℝ

def LineReadings.signedMass (D : LineReadings) (i : Fin 3) : ℝ :=
  D.restClock * (![1-2*D.swap01-D.swap02,1-3*D.swap02,1] : Fin 3 → ℝ) i

def LineReadings.coupling (D : LineReadings) : ℝ :=
  D.charge * Real.sqrt (2*D.wSquare/D.radius^2*(1-D.wSquare/D.zSquare))

def survey (clock g gp radius : ℝ) (L : FamilyLaw) (root : RootPair) : LineReadings :=
  ⟨clock,L.jump root.1 0 1,L.jump root.1 0 2,qEM root,radius,
    chargedMassSq g radius,neutralMassSq g gp radius⟩

theorem survey_mass (clock g gp radius : ℝ) (L : FamilyLaw) (root : RootPair) (i : Fin 3) :
    (survey clock g gp radius L root).signedMass i = clock*gain L i := by
  obtain ⟨h₀,h₁,h₂⟩ := mass_readings L root.1
  fin_cases i <;> simp [LineReadings.signedMass, survey, h₀, h₁, h₂]

theorem survey_coupling (clock g gp radius : ℝ) (L : FamilyLaw) (root : RootPair)
    (hg : 0 < g) (hp : 0 < gp) (hr : radius ≠ 0) :
    (survey clock g gp radius L root).coupling =
      neutralCurrent g gp root (photonAxis g gp) / fieldNorm g gp := by
  have hsum : 0 < g^2+gp^2 := by positivity
  have hpos : 0 ≤ emUnit g gp := by unfold emUnit fieldNorm; positivity
  rw [photon_reads_root]
  simp [LineReadings.coupling, survey, ← em_strength_from_poles g gp radius hr hsum,
    Real.sqrt_sq hpos, mul_comm]

/-- Restricting a block to one oriented spatial link determines the coupling
to that link. χ describes calibrated charge under a change of local phase.
Matrices (including singular hopping blocks) are allowed. -/
theorem unique_link {G : Type*} [Group G] (χ : G →* ℂ) (A : G → SpinMatrix) :
    (∀ l u r, A (l*u*r⁻¹) = (χ l * χ r⁻¹) • A u) ↔
      ∀ u, A u = χ u • A 1 := by
  constructor
  · intro h u
    simpa using h u 1 1
  · intro h l u r
    rw [h (l*u*r⁻¹),h u,map_mul,map_mul,smul_smul]
    congr 1
    ring

variable {n : ℕ}

def LineReadings.tree (D : LineReadings) (i : Fin 3) (p k : Momentum)
    (mom pol : Fin n → Momentum) (ε : Momentum) (u v : Spinor) : ℂ :=
  let C := (D.coupling : ℂ)
  photonObserve (D.signedMass i) p k mom (fun j => C • pol j) (C • ε) u v

/-- Signed mass agrees with the positive rest gap in the positive-gain
chamber. The electromagnetic charge sign uses the positive g,g' convention. -/
theorem tree_from_root (clock g gp radius : ℝ) (L : FamilyLaw) (root : RootPair)
    (hg : 0 < g) (hp : 0 < gp) (hr : radius ≠ 0)
    (i : Fin 3) (p k : Momentum) (mom pol : Fin n → Momentum) (ε : Momentum) (u v : Spinor) :
    let c : ℂ := (neutralCurrent g gp root (photonAxis g gp)/fieldNorm g gp : ℝ)
    (survey clock g gp radius L root).tree i p k mom pol ε u v =
      photonLine (clock*gain L i : ℝ) p k mom (fun j => c • pol j) (c • ε) u v := by
  dsimp only [LineReadings.tree]
  rw [survey_mass, survey_coupling _ _ _ _ _ _ hg hp hr, photonObserve_eq_line]

/-- On-shell predictions only depend on the photon's gauge-equivalence
class, including for non-unit or zero charge and an arbitrary number of legs. -/
theorem tree_on_photon_class (D : LineReadings) (i : Fin 3) (p k : Momentum)
    (mom pol : Fin n → Momentum) (ε : Momentum) (s : ℂ) (u v : Spinor)
    (hu : freeKinetic p (D.signedMass i) *ᵥ u = 0)
    (hv : v ᵥ* freeKinetic (p + (∑ j, mom j) + k) (D.signedMass i) = 0)
    (h₁ : ∀ (σ : Equiv.Perm (Fin n)) (j : Fin n),
      virtuality (prefixMomentum p (mom ∘ σ) j.succ) (D.signedMass i) ≠ 0)
    (h₂ : ∀ (σ : Equiv.Perm (Fin n)) (j : Fin n),
      virtuality (prefixMomentum p (mom ∘ σ) j.castSucc + k) (D.signedMass i) ≠ 0) :
    D.tree i p k mom pol (ε+s • k) u v = D.tree i p k mom pol ε u v := by
  dsimp only [LineReadings.tree]
  rw [smul_add, smul_smul, photonObserve_gauge_shift _ _ _ _ _ _ _ _ _ hu hv h₁ h₂]

end
end MarkovScattering.ParticleRootMass
