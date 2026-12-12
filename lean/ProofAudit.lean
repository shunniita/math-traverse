import Lean

namespace ProofAudit

open Lean Elab Command

private partial def dependencyClosure (env : Environment) (pending : List Name) (seen : NameSet) : NameSet :=
  match pending with
  | [] => seen
  | current :: rest =>
    if seen.contains current then dependencyClosure env rest seen
    else
      let children := ((env.find? current).map (·.getUsedConstantsAsSet.toList)).getD []
      dependencyClosure env (children ++ rest) (seen.insert current)

private def checkProofDependencies (name : Name) (forbidden : Name → Bool) : CommandElabM Unit := do
  let env ← getEnv
  if ((env.find? name).bind (·.value? (allowOpaque := true))).isNone then
    throwError "Proof is unavailable for {name}"
  let violations := (dependencyClosure env [name] {}).toList.filter forbidden
  unless violations.isEmpty do
    throwError "{name} depends on {violations}"
  logInfo m!"Checked dependencies of {name}"

def check : CommandElabM Unit := do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let checked := env.constants.toList.filter fun (name, info) =>
    info.isTheorem && (`MathTraverse).isPrefixOf (privateToUserName name)
  if checked.isEmpty then
    throwError "No MathTraverse theorem declarations found"
  let privateCount := checked.countP fun (name, _) => isPrivateName name
  if privateCount == 0 then
    throwError "The axiom audit did not include any private MathTraverse theorems"
  for (name, _) in checked do
    for axiomName in ← Lean.collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on {axiomName}"
  logInfo m!"Checked axioms of {checked.length} theorem declarations ({privateCount} private)"

  let trigDerivatives := [`Real.hasDerivAt_sin, `Real.hasDerivAt_cos, `Complex.hasDerivAt_sin,
    `Complex.hasDerivAt_cos, `Real.deriv_sin, `Real.deriv_cos]
  let derivativeControl := dependencyClosure env [`Real.sin_ge_sub_cube] {}
  unless trigDerivatives.any derivativeControl.contains do
    throwError "The trigonometric audit control did not find a transitive derivative dependency"
  let forbiddenTrig := trigDerivatives ++ [`Real.sin_ge_sub_cube, `Real.sin_gt_sub_cube]
  for name in [`MathTraverse.ArcComparison.geometricPi_eq_realPi,
      `MathTraverse.TrigDerivatives.sine_hasDerivAt, `MathTraverse.TrigDerivatives.cosine_hasDerivAt,
      `MathTraverse.IntegralCalculus.circle_area_from_vertical_slices] do
    checkProofDependencies name forbiddenTrig.contains

  let isReal (name : Name) : Bool :=
    name == `Real || name.toString.startsWith "Real." || name.toString.startsWith "MathTraverse.Limits."
  let realControl := dependencyClosure env [`MathTraverse.DecimalReals.Decimal.value_isLUB] {}
  unless realControl.toList.any isReal do
    throwError "The decimal-completeness audit control did not find a Real dependency"
  checkProofDependencies `MathTraverse.DecimalReals.SignedDecimal.exists_least_upper_bound isReal

end ProofAudit
