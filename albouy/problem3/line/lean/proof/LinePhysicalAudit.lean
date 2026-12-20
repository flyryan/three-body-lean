import LinePhysicalFinal
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Three Three.RealPhase Three.RealPhase.Data

#print Three.LinePhysical.Tests
#print Three.LinePhysical.Ordered
#print Three.LineShape.Euler
#print Three.LineShape.SingleShape
#print Three.Collinear.Description
#print Three.Collinear.Test

#check Three.LinePhysical.pin
#print axioms Three.LinePhysical.pin
#check Three.LinePhysical.metric
#print axioms Three.LinePhysical.metric
#check Three.LinePhysical.forced
#print axioms Three.LinePhysical.forced
#check Three.LinePhysical.ordered
#print axioms Three.LinePhysical.ordered
#check Three.LinePhysical.common
#print axioms Three.LinePhysical.common
#check Three.LinePhysical.direct
#print axioms Three.LinePhysical.direct
#check Three.LinePhysical.joint
#print axioms Three.LinePhysical.joint
#check Three.LinePhysical.zero
#print axioms Three.LinePhysical.zero
#check Three.LinePhysical.euler_iff
#print axioms Three.LinePhysical.euler_iff
#check Three.LinePhysical.shape_iff
#print axioms Three.LinePhysical.shape_iff
#check Three.LinePhysical.classify
#print axioms Three.LinePhysical.classify

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut todo := #[`Three.LinePhysical.joint]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for y in ci.getUsedConstantsAsSet do
        if !seen.contains y then todo := todo.push y
  for y in [`Three.LinePhysical.ordered,`Three.LinePhysical.pin,`Three.LineOrdered.physical,
            `Three.LineFrames.locked,`Three.LineFrames.lifted,`Three.LinePhysical.common,
            `Three.LineAxis.realize,`Three.LineAxis.Frame.equations,`Three.LineJoint.test,
            `Three.LineCentral.low,`Three.LineValue.Along.low,`Three.LineConjugates.produce,
            `Three.LineAdjoin.split,`Three.LineGaps.system,`Three.LineJoint.clear,
            `Three.LinePlaces.charts,`Three.LineWedge.pair,`Three.LineCentral.exists_positive,
            `Three.LineIdentity.simultaneous] do
    unless seen.contains y do throwError "missing {y}"
    IO.println s!"required {y}"
  for y in [`Three.LinePhysical.classify,`Three.LinePhysical.forced,`Three.LineFrames.change,
            `Three.LineTable.impossible,`Three.LineMoment.conflict,`Three.LineComplex.harmonic,
            `Three.LineSheet.radial,`Three.LineGaps.radial,`Three.LineAdjoin.impossible,
            `Three.LineConjugates.impossible,`Three.LineSheet.transcendental] do
    if seen.contains y then throwError "unexpected {y}"
    IO.println s!"absent {y}"
  IO.println "PASS. Direct positive-root route."

