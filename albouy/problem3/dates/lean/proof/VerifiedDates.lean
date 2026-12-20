import PoleClockSeries
import PoleClockRemainder
import PoleClockFactor
import PoleClockCycle
import PoleClockDrift
import PoleClockQuotient
import PoleClockField
import PoleClockLimits
import PoleClockScaled
import PoleClockBalance
import PoleClockPeel
import PoleClockResidue
import PoleClockFinal
import PoleClockAudit
import PoleEllipseSeed
import PoleEllipseAxes
import PoleEllipseRadius
import PoleEllipseShape
import PoleEllipseEndpoints
import PoleEllipseAnalytic
import PoleEllipseEquations
import PoleEllipseChoose
import PoleEllipseCycle
import PoleEllipseAudit
import PoleChartOperations
import PoleChartData
import PoleChartOpen
import PoleChartVelocity
import PoleChartReady
import PoleChartRegular
import PoleChartRates
import PoleChartVariation
import PoleChartTide
import PoleChartPerturbation
import PoleChartStationary
import PoleChartFree
import PoleChartBoundary
import PoleChartAccess
import PoleChartRegion
import PoleChartAudit
import PoleJacobiPair
import PoleJacobiCenter
import PoleJacobiMeasure
import PoleJacobiLeg
import PoleJacobiShell
import PoleJacobiChoice
import PoleJacobiForce
import PoleJacobiPassage
import PoleJacobiCorrect
import PoleJacobiRates
import PoleJacobiReturn
import PoleJacobiReadback
import PoleJacobiAudit
import PoleTestReduce
import PoleTestRadii
import PoleTestPhase
import PoleTestInverse
import PoleTestRead
import PoleTestRoom
import PoleTestVisible
import PoleTestRate
import PoleTestFinal
import PoleTestAudit
import PoleTimeSum
import PoleTimeDrop
import PoleTimeLeading
import PoleTimePoly
import PoleTimeGeneral
import PoleTimePhysical
import PoleTimeFinal
import PoleTimeAudit
import PoleFlatShift
import PoleFlatRestrict
import PoleFlatPlane
import PoleFlatCycles
import PoleFlatAxes
import PoleFlatRead
import PoleFlatContinuous
import PoleFlatAccess
import PoleFlatPhysical
import PoleFlatRows
import PoleFlatVisible
import PoleFlatRate
import PoleFlatClock
import PoleFlatFinal
import PoleFlatAudit
import FastMeshTest
import FastMeshUniform
import FastMeshSpace
import FastMeshGrid
import FastMeshRepeat
import FastMeshRigid
import FastMeshTime
import FastMeshMove
import FastMeshFinal
import FastMeshAudit
import FastRowBasic
import FastRowTail
import FastRowVisible
import FastRowExtract
import FastRowDiff
import FastRowStrip
import FastRowPatch
import FastRowFinal
import FastRowAudit
import FastTurnRatio
import FastTurnLap
import FastTurnPair
import FastTurnRide
import FastTurnWalk
import FastTurnFinal
import FastTurnAudit
import FastSlideStill
import FastSlidePowers
import FastSlideStep
import FastSlideMatched
import FastSlideLimits
import FastSlideBoundary
import FastSlideFinal
import FastSlideAudit
import FastLapCycle
import FastLapShort
import FastLapCut
import FastLapRoom
import FastLapSlice
import FastLapAudit
import FastFlowState
import FastFlowTrack
import FastFlowWindow
import FastFlowPlane
import FastFlowAudit
import FastTermsSum
import FastTermsVelocity
import FastTermsReduce
import FastTermsBridge
import FastTermsFinal
import FastTermsAudit
import FastAnalyticIntegral
import FastAnalyticPath
import FastAnalyticSolve
import FastAnalyticFinal
import FastAnalyticAudit
import FastGridRead
import FastGridPair
import FastGridRuns
import FastGridSpan
import FastGridTimes
import FastGridAtoms
import FastGridCompare
import FastGridSlice
import FastGridFinal
import FastGridAudit
import FastHeadRegion
import FastHeadDrift
import FastHeadPartial
import FastHeadWitness
import FastHeadCompare
import FastHeadExtend
import FastHeadProduct
import FastHeadFinal
import FastHeadAudit
import FastPivotSum
import FastPivotEliminate
import FastPivotList
import FastPivotDegree
import FastPivotAudit
import FastZoneSum
import FastZoneDrop
import FastZonePoly
import FastZoneFinal
import FastZoneAudit
import FastSeedAround
import FastSeedDate
import FastSeedHit
import FastSeedTest
import FastSeedFinal
import FastSeedAudit
import FastCatalogLevels
import FastCatalogMany
import FastCatalogWide
import FastCatalogTests
import FastCatalogEdge
import FastCatalogFinal
import FastCatalogAudit
import FastOriginZero
import FastOriginLists
import FastOriginTrace
import FastOriginFibre
import FastOriginForm
import FastOriginTwo
import FastOriginPlace
import FastOriginShift
import FastOriginOnly
import FastOriginFinal
import FastOriginAudit
import PlanarAllFinal
import Lean.Util.CollectAxioms

/- Diagnostic only. It supplies no definitions or lemmas to the proof. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let wanted : Array String := #["PoleClockSeries", "PoleClockRemainder", "PoleClockFactor", "PoleClockCycle", "PoleClockDrift", "PoleClockQuotient", "PoleClockField", "PoleClockLimits", "PoleClockScaled", "PoleClockBalance", "PoleClockPeel", "PoleClockResidue", "PoleClockFinal", "PoleClockAudit", "PoleEllipseSeed", "PoleEllipseAxes", "PoleEllipseRadius", "PoleEllipseShape", "PoleEllipseEndpoints", "PoleEllipseAnalytic", "PoleEllipseEquations", "PoleEllipseChoose", "PoleEllipseCycle", "PoleEllipseAudit", "PoleChartOperations", "PoleChartData", "PoleChartOpen", "PoleChartVelocity", "PoleChartReady", "PoleChartRegular", "PoleChartRates", "PoleChartVariation", "PoleChartTide", "PoleChartPerturbation", "PoleChartStationary", "PoleChartFree", "PoleChartBoundary", "PoleChartAccess", "PoleChartRegion", "PoleChartAudit", "PoleJacobiPair", "PoleJacobiCenter", "PoleJacobiMeasure", "PoleJacobiLeg", "PoleJacobiShell", "PoleJacobiChoice", "PoleJacobiForce", "PoleJacobiPassage", "PoleJacobiCorrect", "PoleJacobiRates", "PoleJacobiReturn", "PoleJacobiReadback", "PoleJacobiAudit", "PoleTestReduce", "PoleTestRadii", "PoleTestPhase", "PoleTestInverse", "PoleTestRead", "PoleTestRoom", "PoleTestVisible", "PoleTestRate", "PoleTestFinal", "PoleTestAudit", "PoleTimeSum", "PoleTimeDrop", "PoleTimeLeading", "PoleTimePoly", "PoleTimeGeneral", "PoleTimePhysical", "PoleTimeFinal", "PoleTimeAudit", "PoleFlatShift", "PoleFlatRestrict", "PoleFlatPlane", "PoleFlatCycles", "PoleFlatAxes", "PoleFlatRead", "PoleFlatContinuous", "PoleFlatAccess", "PoleFlatPhysical", "PoleFlatRows", "PoleFlatVisible", "PoleFlatRate", "PoleFlatClock", "PoleFlatFinal", "PoleFlatAudit", "FastMeshTest", "FastMeshUniform", "FastMeshSpace", "FastMeshGrid", "FastMeshRepeat", "FastMeshRigid", "FastMeshTime", "FastMeshMove", "FastMeshFinal", "FastMeshAudit", "FastRowBasic", "FastRowTail", "FastRowVisible", "FastRowExtract", "FastRowDiff", "FastRowStrip", "FastRowPatch", "FastRowFinal", "FastRowAudit", "FastTurnRatio", "FastTurnLap", "FastTurnPair", "FastTurnRide", "FastTurnWalk", "FastTurnFinal", "FastTurnAudit", "FastSlideStill", "FastSlidePowers", "FastSlideStep", "FastSlideMatched", "FastSlideLimits", "FastSlideBoundary", "FastSlideFinal", "FastSlideAudit", "FastLapCycle", "FastLapShort", "FastLapCut", "FastLapRoom", "FastLapSlice", "FastLapAudit", "FastFlowState", "FastFlowTrack", "FastFlowWindow", "FastFlowPlane", "FastFlowAudit", "FastTermsSum", "FastTermsVelocity", "FastTermsReduce", "FastTermsBridge", "FastTermsFinal", "FastTermsAudit", "FastAnalyticIntegral", "FastAnalyticPath", "FastAnalyticSolve", "FastAnalyticFinal", "FastAnalyticAudit", "FastGridRead", "FastGridPair", "FastGridRuns", "FastGridSpan", "FastGridTimes", "FastGridAtoms", "FastGridCompare", "FastGridSlice", "FastGridFinal", "FastGridAudit", "FastHeadRegion", "FastHeadDrift", "FastHeadPartial", "FastHeadWitness", "FastHeadCompare", "FastHeadExtend", "FastHeadProduct", "FastHeadFinal", "FastHeadAudit", "FastPivotSum", "FastPivotEliminate", "FastPivotList", "FastPivotDegree", "FastPivotAudit", "FastZoneSum", "FastZoneDrop", "FastZonePoly", "FastZoneFinal", "FastZoneAudit", "FastSeedAround", "FastSeedDate", "FastSeedHit", "FastSeedTest", "FastSeedFinal", "FastSeedAudit", "FastCatalogLevels", "FastCatalogMany", "FastCatalogWide", "FastCatalogTests", "FastCatalogEdge", "FastCatalogFinal", "FastCatalogAudit", "FastOriginZero", "FastOriginLists", "FastOriginTrace", "FastOriginFibre", "FastOriginForm", "FastOriginTwo", "FastOriginPlace", "FastOriginShift", "FastOriginOnly", "FastOriginFinal", "FastOriginAudit"]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut counted := 0
  let mut proofs := 0
  let mut used : Array Name := #[]
  let mut found : Array String := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!.toString
    unless wanted.contains mod do continue
    found := found.push mod
    let mut num := 0
    for ci in env.header.moduleData[i]!.constants do
      match ci with
      | .axiomInfo _ => throwError "own axiom {ci.name}"
      | _ => pure ()
      let ax ← Lean.collectAxioms ci.name
      for a in ax do
        unless allowed.contains a do throwError "unapproved axiom {a} at {ci.name}"
        unless used.contains a do used := used.push a
      if ci.isTheorem then proofs := proofs + 1
      counted := counted + 1
      num := num + 1
    IO.println s!"{mod} {num}"
  for m in wanted do
    unless found.contains m do throwError "module not in import closure {m}"
  IO.println s!"PASS. {found.size} proof modules, {counted} constants including {proofs} theorem declarations. Axioms {used}"
