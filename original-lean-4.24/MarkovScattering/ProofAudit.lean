import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! A build-time guard shared by the library and its negative control. -/
open Lean Elab Command

elab "#audit_markov_proofs" : command => do
  let env ← getEnv
  let mut claims := #[]
  for (name, info) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.header.mainModule
    if (`MarkovScattering).isPrefixOf moduleName && (info matches .thmInfo _ | .axiomInfo _) then
      claims := claims.push name
  if claims.isEmpty then throwError "The proof audit found no project theorems"
  let (_, result) := ((claims.forM CollectAxioms.collect).run env).run {}
  let foundations := #[``propext, ``Classical.choice, ``Quot.sound]
  for dependency in result.axioms do
    unless foundations.contains dependency do
      throwError "Project proofs depend on the extra axiom {dependency}"
  logInfo m!"Audited {claims.size} theorem and axiom declarations, including private and generated lemmas."
