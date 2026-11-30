import MarkovScattering.ParticlePhotonLimit
import MarkovScattering.ParticleRootMassNeutral

namespace MarkovScattering.ParticlePhoton.Limit

open ParticleRootMass ParticleSpecies.Bosons

noncomputable section

/-- The charge inserted in every spatial Wilson gate can be calibrated by
the normalized neutral-current reading of the same matter root. -/
theorem source_charge_from_photon_axis {J : Type*} [DecidableEq J]
    (a g gp : ℝ) (r : RootPair) (p : Finset J → ParticlePhoton.Momentum)
    (k : J → ParticlePhoton.Momentum) (ε : J → Fin 3 → ℂ) (T S : Finset J) :
    latticeSource a (neutralCurrent g gp r (photonAxis g gp) / fieldNorm g gp) p k ε T S =
      latticeSource a (emUnit g gp * qEM r) p k ε T S := by
  rw [photon_reads_root]

/-- Both orbitals joined by the neutral mass flip see the same complete
source block, including the finite-spacing contacts. -/
theorem source_charge_agrees_on_mass_flip {J : Type*} [DecidableEq J]
    (a g gp : ℝ) (r : RootPair) (v : Fin 3) (p : Finset J → ParticlePhoton.Momentum)
    (k : J → ParticlePhoton.Momentum) (ε : J → Fin 3 → ℂ) (T S : Finset J) :
    latticeSource a (neutralCurrent g gp (rootFlip r v) (photonAxis g gp) / fieldNorm g gp) p k ε T S =
      latticeSource a (neutralCurrent g gp r (photonAxis g gp) / fieldNorm g gp) p k ε T S := by
  rw [photon_agrees_on_flip]

end
end MarkovScattering.ParticlePhoton.Limit
