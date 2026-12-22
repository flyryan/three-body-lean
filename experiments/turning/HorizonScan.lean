import HorizonAudit
import Lean.Util.CollectAxioms

/- This separate audit only reports dependencies. It contributes no proof. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut mods := 0
  let mut num := 0
  let mut lemmas := 0
  let mut used : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let home := env.header.moduleNames[i]!
    if !(`LinePivot).isPrefixOf home && !(`LineEven).isPrefixOf home && !(`LineHinge).isPrefixOf home && !(`LineHorizon).isPrefixOf home && !(`LineCluster).isPrefixOf home && !(`LinePorts).isPrefixOf home && !(`LineGram).isPrefixOf home && !(`LineFibre).isPrefixOf home && !(`LineArea).isPrefixOf home && !(`LineChart).isPrefixOf home && !(`LineSite).isPrefixOf home && !(`LineGrid).isPrefixOf home && !(`LineAtlas).isPrefixOf home && !(`LineRibbon).isPrefixOf home && !(`LineRecast).isPrefixOf home && !(`LineFold).isPrefixOf home && !(`LineAdapt).isPrefixOf home && !(`LineCurve).isPrefixOf home && !(`LineMirror).isPrefixOf home && !(`ExitTest).isPrefixOf home && !(`LineLanes).isPrefixOf home && !(`LineDigits).isPrefixOf home && !(`LineScale).isPrefixOf home && !(`LineRadial).isPrefixOf home && !(`LineVary).isPrefixOf home && !(`LineBuild).isPrefixOf home && !(`LineGrain).isPrefixOf home && !(`LineMarks).isPrefixOf home && !(`LinePairs).isPrefixOf home && !(`LineZero).isPrefixOf home && !(`LineNormal).isPrefixOf home && !(`LineBasis).isPrefixOf home && !(`LineSpan).isPrefixOf home && !(`LineJet).isPrefixOf home && !(`LineMoment).isPrefixOf home && !(`LineSign).isPrefixOf home && !(`LinePencil).isPrefixOf home && !(`LineBridge).isPrefixOf home && !(`LineBalance).isPrefixOf home && !(`LineCensus).isPrefixOf home && !(`MassCount).isPrefixOf home && !(`MassPath).isPrefixOf home && !(`LineOpen).isPrefixOf home && !(`RealPatch).isPrefixOf home && !(`LineControl).isPrefixOf home && !(`LinePack).isPrefixOf home && !(`LineSeries).isPrefixOf home && !(`LineGuard).isPrefixOf home && !(`EqualStep).isPrefixOf home && !(`Strait).isPrefixOf home && !(`Firth).isPrefixOf home && !(`Axis).isPrefixOf home && !(`Beam).isPrefixOf home && !(`Brine).isPrefixOf home && !(`Chords).isPrefixOf home && !(`Compass).isPrefixOf home && !(`Cove).isPrefixOf home && !(`Crown).isPrefixOf home && !(`Dune).isPrefixOf home && !(`Ferry).isPrefixOf home && !(`Foam).isPrefixOf home && !(`Four).isPrefixOf home && !(`Harbor).isPrefixOf home && !(`Horizon).isPrefixOf home && !(`Jetty).isPrefixOf home && !(`Keel).isPrefixOf home && !(`Lane).isPrefixOf home && !(`Lath).isPrefixOf home && !(`Loft).isPrefixOf home && !(`Loom).isPrefixOf home && !(`Moor).isPrefixOf home && !(`Oar).isPrefixOf home && !(`Outbound).isPrefixOf home && !(`ParabolicEscape).isPrefixOf home && !(`Pier).isPrefixOf home && !(`Quay).isPrefixOf home && !(`Reed).isPrefixOf home && !(`Ridge).isPrefixOf home && !(`Sail).isPrefixOf home && !(`Shadow).isPrefixOf home && !(`Shuttle).isPrefixOf home && !(`Skiff).isPrefixOf home && !(`Stern).isPrefixOf home && !(`Survey).isPrefixOf home && !(`Tack).isPrefixOf home && !(`Tern).isPrefixOf home && !(`Tilt).isPrefixOf home && !(`VelocityTriangle).isPrefixOf home && !(`Wake).isPrefixOf home then continue
    mods := mods + 1
    for ci in env.header.moduleData[i]!.constants do
      let n := ci.name
      let dep ← Lean.collectAxioms n
      for x in dep do
        unless [`propext,`Classical.choice,`Quot.sound].contains x do
          throwError "unexpected dependency {x} at {n}"
        if !(used.contains x) then used := used.push x
      num := num + 1
      if ci.isTheorem && !n.isInternal && !n.isImplementationDetail && !Lean.isPrivateName n then
        lemmas := lemmas + 1
        IO.println s!"{home} {n} {dep}"
  IO.println s!"{mods} modules, {num} exported constants, {lemmas} named theorems, {used}"
  if mods != 1872 then throwError "unexpected number of modules"
