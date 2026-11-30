import MarkovScattering
import Lean.Util.CollectAxioms

run_meta do
  for name in [``MarkovScattering.planar_trace_return_eq_tree_amplitude,
      ``MarkovScattering.WordGeometry.affine_section,
      ``MarkovScattering.WordGeometry.affineKernel_injective,
      ``MarkovScattering.Sewing.pairwise_channel_compatibility,
      ``MarkovScattering.PhotonExchangeOrders.three_photon_exchange_six_orders,
      ``MarkovScattering.ChebyshevChamber.neighborNumerator_eq_spectralNumerator,
      ``MarkovScattering.PositiveReturnCertificate.same_all_readings_of_four,
      ``MarkovScattering.MollerSoft.fixedPointCancellation,
      ``MarkovScattering.MollerSoft.binPairDifferences] do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected axiom {dep} in {name}"
    Lean.logInfo m!"Verified {name}: {deps}"
