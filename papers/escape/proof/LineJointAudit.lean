import LineJointFinal
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Three Three.RealPhase Three.RealPhase.Data

#print Three.LineJoint.Locked
#print Three.LineJoint.Both
#print Three.LineJoint.test

#check Three.LineJoint.clear
#print axioms Three.LineJoint.clear
#check Three.LineJoint.with_list
#print axioms Three.LineJoint.with_list
#check Three.LineJoint.finite
#print axioms Three.LineJoint.finite
#check Three.LineJoint.required
#print axioms Three.LineJoint.required
#check Three.LineJoint.motion
#print axioms Three.LineJoint.motion
#check Three.LineJoint.test
#print axioms Three.LineJoint.test

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut todo := #[`Three.LineJoint.test]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for y in ci.getUsedConstantsAsSet do
        if !seen.contains y then todo := todo.push y
  for y in [`Three.LineCentral.low,`Three.LineValue.Along.low,`Three.LineConjugates.produce,
            `Three.LineAdjoin.split,`Three.LineGaps.system,`Three.LineJoint.clear,
            `Three.LinePlaces.charts,`Three.LineWedge.pair,`Three.LineCentral.exists_positive,
            `Three.LineIdentity.simultaneous] do
    unless seen.contains y do throwError "missing {y}"
    IO.println s!"required {y}"
  for y in [`Three.LineTable.impossible,`Three.LineMoment.conflict,`Three.LineComplex.harmonic,
            `Three.LineSheet.radial,`Three.LineGaps.radial,`Three.LineAdjoin.impossible,
            `Three.LineConjugates.impossible,`Three.LineSheet.transcendental] do
    if seen.contains y then throwError "unexpected {y}"
    IO.println s!"absent {y}"
  IO.println "PASS. Direct positive-root route."
