import Ledger.Pieces
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut named := 0
  let mut modules : Nat := 0
  let mut axioms : NameSet := {}
  for idx in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[idx]!
    if name.toString.startsWith "ThreeBody.WaveSeven" &&
       ! ["ThreeBody.WaveSevenField", "ThreeBody.WaveSevenLo", "ThreeBody.WaveSevenHi",
         "ThreeBody.WaveSevenInput"].contains name.toString then
      throwError "Unexpected order-seven dependency: {name}"
    unless name.getRoot == `Ledger do continue
    modules := modules+1
    for c in env.header.moduleData[idx]!.constants do
      count := count+1
      if let .axiomInfo _ := c then throwError "New axiom {c.name}"
      if c.isTheorem && !c.name.isInternal && !isPrivateName c.name then
        named := named+1
      for a in ← Lean.collectAxioms c.name do
        unless [`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {c.name}"
        axioms := axioms.insert a
  unless modules == 5 do throwError "Wrong proof module count {modules}"
  IO.println s!"{modules} modules, {count} constants, {named} theorems. {axioms.toList}."

open ThreeBody.Space.Tidal.Shooting.Reduce
#print axioms Plan.exact_rows
#print axioms Plan.exact_ledger
#print axioms Plan.recover
#print axioms Plan.certified
#print axioms Plan.all
#print axioms Plan.combined
#print axioms Plan.represents
#print axioms Plan.price_of_test
