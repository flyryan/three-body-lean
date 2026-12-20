import BravoAudit
import Lean.Util.CollectAxioms

/- Diagnostic only. It supplies no definitions or lemmas to the proof. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let wanted : Array String := #["Ephem.Profile", "Ephem.Scale", "Ephem.Triangles", "Ephem.Exclusion", "Ephem.Fine", "Ephem.Arc", "Ephem.Shares", "Ephem.Energy", "Ephem.Angle", "Ephem.Drift", "Ephem.Transport", "Ephem.Rates", "Ephem.Mean", "Ephem.Circle", "Ephem.Holder", "Ephem.Readout", "Ephem.Estimate", "Ephem.Senses", "Ephem.Sample", "Ephem.Outside", "Ephem.Values", "Ephem.Launch", "Ephem.Instrument", "Ephem.Pivot", "Ephem.Local", "Ephem.Bridge", "Ephem.Forecast", "Ephem.Middle", "Ephem.Dates", "EphemCases", "EphemTightBlock", "EphemTightJoin", "EphemResult", "Drive.Tag","Drive.Root","Drive.Clock","Drive.Cross","Drive.Stable","Drive.Grid","Drive.Portion","Drive.Sweep","Drive.Table","Drive.Sharp","Drive.Rows","Drive.Count","Drive.Flight","DriveResult","Bravo.Snapshot","Bravo.Read","Bravo.Measure","Bravo.Pass","Bravo.Calibrate","Bravo.Pivot","Bravo.Arc","Bravo.High","Bravo.Low","Bravo.Windows","Bravo.Confinement","Bravo.Index","Bravo.Signal","Bravo.Clock","Bravo.Passages","Bravo.Table","Bravo.Rows","Bravo.Prediction","BravoResult"]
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
