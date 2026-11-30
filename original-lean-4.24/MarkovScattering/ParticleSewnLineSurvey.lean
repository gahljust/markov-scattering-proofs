import MarkovScattering.ParticleSewnLine
import MarkovScattering.ParticleRootMassLine

namespace MarkovScattering.ParticleSewnLine

open ParticleDiracLine ParticleRootMass

noncomputable section

/-- Use the calibrated family gap and signed electromagnetic coupling to
construct an actual sewn line, with independent boundary spin preparations. -/
def surveyedLine (readings : LineReadings) (i : Fin 3) (p pf : Momentum) (u v : Spinor) : Line :=
  Line.prepare (readings.signedMass i) readings.coupling p pf u v

theorem surveyedLine_eq_root (clock g gp radius : ℝ) (L : FamilyLaw) (root : RootPair)
    (hg : 0 < g) (hp : 0 < gp) (hr : radius ≠ 0)
    (i : Fin 3) (p pf : Momentum) (u v : Spinor) :
    surveyedLine (survey clock g gp radius L root) i p pf u v =
      Line.prepare (clock * gain L i : ℝ)
        (neutralCurrent g gp root (ParticleSpecies.Bosons.photonAxis g gp) / fieldNorm g gp : ℝ)
        p pf u v := by
  unfold surveyedLine
  rw [survey_mass, survey_coupling _ _ _ _ _ _ hg hp hr]

theorem surveyedLine_onShell (readings : LineReadings) (i : Fin 3) (p pf : Momentum)
    (u v : Spinor) (hp : virtuality p (readings.signedMass i) = 0)
    (hq : virtuality pf (readings.signedMass i) = 0) :
    (surveyedLine readings i p pf u v).OnShell :=
  Line.prepare_onShell _ _ _ _ _ _ hp hq

end
end MarkovScattering.ParticleSewnLine
