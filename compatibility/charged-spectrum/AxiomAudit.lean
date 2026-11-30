import Lean.Util.CollectAxioms
import MarkovScattering.ChargedSpectrumConnected

open Lean

run_meta do
  let targets :=
    [``MarkovScattering.ChargedSpectrum.Sites.reversible_frame,
      ``MarkovScattering.ChargedSpectrum.Sites.dataFromNeutralProbe_eq,
      ``MarkovScattering.ChargedSpectrum.Sites.predict_all_multiplicities,
      ``MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_model,
      ``MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_connected,
      ``MarkovScattering.ChargedSpectrum.Sites.physical_on_shell_data_determine_connected]
  for target in targets do
    for axiomName in (← Lean.collectAxioms target) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on unexpected axiom {axiomName}"
    logInfo m!"Verified {target}"
