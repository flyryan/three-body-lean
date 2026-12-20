import Rotor.Answer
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
    if !(`Brine).isPrefixOf home && !(`Cove).isPrefixOf home && !(`Dune).isPrefixOf home && !(`Ferry).isPrefixOf home && !(`Four).isPrefixOf home && !(`Harbor).isPrefixOf home && !(`Horizon).isPrefixOf home && !(`Jetty).isPrefixOf home && !(`Moor).isPrefixOf home && !(`Outbound).isPrefixOf home && !(`ParabolicEscape).isPrefixOf home && !(`ProbeAlways).isPrefixOf home && !(`Quay).isPrefixOf home && !(`Reed).isPrefixOf home && !(`Rotor).isPrefixOf home && !(`Skiff).isPrefixOf home && !(`Stern).isPrefixOf home && !(`Tern).isPrefixOf home && !(`Tilt).isPrefixOf home && !(`VelocityTriangle).isPrefixOf home then continue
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
  if mods != 491 then throwError "unexpected number of modules"
