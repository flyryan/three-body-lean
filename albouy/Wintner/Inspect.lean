import Bank.Answer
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
    if !(`Axis).isPrefixOf home && !(`Bank).isPrefixOf home && !(`Beam).isPrefixOf home && !(`Chords).isPrefixOf home && !(`Crown).isPrefixOf home && !(`Foam).isPrefixOf home && !(`Four).isPrefixOf home && !(`Horizon).isPrefixOf home && !(`Inlet).isPrefixOf home && !(`Keel).isPrefixOf home && !(`Lane).isPrefixOf home && !(`Lath).isPrefixOf home && !(`Loft).isPrefixOf home && !(`Loom).isPrefixOf home && !(`Oar).isPrefixOf home && !(`Outbound).isPrefixOf home && !(`Pier).isPrefixOf home && !(`Reef).isPrefixOf home && !(`Ridge).isPrefixOf home && !(`Sail).isPrefixOf home && !(`Shadow).isPrefixOf home && !(`Shoal).isPrefixOf home && !(`Shuttle).isPrefixOf home && !(`Sill).isPrefixOf home && !(`Tack).isPrefixOf home && !(`Tide).isPrefixOf home && !(`Tilt).isPrefixOf home && !(`Wake).isPrefixOf home then continue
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
  if mods != 781 then throwError "unexpected number of modules"
