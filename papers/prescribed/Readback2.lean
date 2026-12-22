module
import all Separated
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  let guardNames := [`ThreeBody.Space.Sides.Existence,`ThreeBody.Space.Tidal.LongRange.Inertia.Classifies]
  let checklist : List (Name × List Name) := [
    (`ThreeBody.Release.Planar.launch,[]),
    (`ThreeBody.Release.Planar.neighborhood,[]),
    (`ThreeBody.Release.full_order_iff,[]),
    (`ThreeBody.Release.keeps_longest_iff,[]),
    (`ThreeBody.Release.open_upsets,[]),
    (`ThreeBody.Release.short_tent,[]),
    (`ThreeBody.Release.tall_tent,[]),
    (`ThreeBody.Space.Sides.five,[]),
    (`ThreeBody.Space.Sides.earlier,[]),
    (`ThreeBody.Space.Sides.three,[]),
    (`ThreeBody.Space.Sides.four,[]),
    (`ThreeBody.Space.Sides.uniform_iff,[]),
    (`ThreeBody.Space.Sides.inputs,[]),
    (`ThreeBody.Space.Sides.Example.separate,[]),
    (`ThreeBody.Space.Congruence.together_iff,[]),
    (`ThreeBody.Space.Congruence.classify,[]),
    (`ThreeBody.Space.Congruence.at_most_two,[]),
    (`ThreeBody.Space.Congruence.fifth,[]),
    (`ThreeBody.Space.Congruence.resolution,[]),
    (`ThreeBody.Space.Congruence.partner,[]),
    (`ThreeBody.Space.Congruence.ambiguous_iff,[]),
    (`ThreeBody.Space.Sides.minimum,[]),
    (`ThreeBody.Space.Sides.possible,[]),
    (`ThreeBody.Space.Sides.rivals,[]),
    (`ThreeBody.Space.Sides.enough,[]),
    (`ThreeBody.Space.Sides.measured,[]),
    (`ThreeBody.Space.Sides.line,[]),
    (`ThreeBody.Space.Sides.order_equilateral,[]),
    (`ThreeBody.Space.Sides.Turn.alternatives,[]),
    (`ThreeBody.Space.Sides.Turn.along_line,[]),
    (`ThreeBody.Space.Signal.same_contacts,[]),
    (`ThreeBody.Space.Signal.agree_overlap,[]),
    (`ThreeBody.Space.Signal.complete_record,[]),
    (`ThreeBody.Space.Signal.from_samples,[`ThreeBody.Space.Tidal.LongRange.Inertia.Classifies]),
    (`ThreeBody.Space.Signal.finite_record,[`ThreeBody.Space.Tidal.LongRange.Inertia.Classifies]),
    (`ThreeBody.Space.Signal.every_date,[]),
    (`ThreeBody.Space.Signal.finite_common,[]),
    (`ThreeBody.Space.Signal.complete_iff,[`ThreeBody.Space.Tidal.LongRange.Inertia.Classifies]),
    (`ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Lift.universal,[`ThreeBody.Space.Tidal.LongRange.Inertia.Classifies]),
    (`ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Lift.Universal.contact,[]),
    (`ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Lift.bound,[`ThreeBody.Space.Tidal.LongRange.Inertia.Classifies]),
    (`ThreeBody.Space.Signal.same_outcome,[`ThreeBody.Space.Tidal.LongRange.Inertia.Classifies]),
    (`ThreeBody.Space.Tidal.LongRange.Inertia.Reading.tail,[]),
    (`ThreeBody.Space.Tidal.LongRange.Inertia.reading_tail_iff,[]),
    (`ThreeBody.Space.Binary.observe,[]),
    (`ThreeBody.Space.Signal.ordinary_iff,[]),
    (`ThreeBody.Space.Signal.overlap,[]),
    (`ThreeBody.Space.Signal.same_lifetime,[]),
    (`ThreeBody.Space.Signal.ordinary_test,[]),
    (`ThreeBody.Space.Signal.Common.of_samples,[]),
    (`ThreeBody.Space.Flight.impact₁,[]),
    (`ThreeBody.Space.Flight.cusp₁,[]),
    (`ThreeBody.Space.Flight.impact₂,[]),
    (`ThreeBody.Space.Flight.cusp₂,[]),
    (`ThreeBody.Space.Flight.impact₃,[]),
    (`ThreeBody.Space.Flight.cusp₃,[]),
    (`ThreeBody.Space.MaximalFlight.regular_launch,[]),
    (`ThreeBody.Space.Binary.Path.bound,[]),
    (`ThreeBody.Space.Signal.finite_launch,[`ThreeBody.Space.Tidal.LongRange.Inertia.Classifies]),
    (`ThreeBody.Space.Sides.Scatter.separated,[])]
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut selected : Nat := 0
  let mut used : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    unless env.header.moduleNames[i]! == `Separated do continue
    for ci in env.header.moduleData[i]!.constants do
      count := count + 1
      if ci.name == `ThreeBody.Space.Sides.Existence || ci.type.getUsedConstants.contains `ThreeBody.Space.Sides.Existence then
        throwError "Unexpected Existence dependency on {ci.name}"
      match ci with
      | .axiomInfo _ => throwError "own axiom {ci.name}"
      | _ => pure ()
      let ax ← Lean.collectAxioms ci.name
      for a in ax do
        unless allowed.contains a do throwError "unapproved axiom {a} at {ci.name}"
        unless used.contains a do used := used.push a
      if ci.isTheorem then thms := thms+1
      for (target,premises) in checklist do
        if target == ci.name then
          unless ci.isTheorem do throwError "selected target {target} is not a theorem"
          let names := ci.type.getUsedConstants
          for g in guardNames do
            unless names.contains g == premises.contains g do
              throwError "unexpected premise set on {target} for {g}"
          selected := selected+1
          IO.println s!"Checked {target} {premises} {ax}"
  unless count == 1721 do throwError "unexpected declaration count {count}"
  unless selected == 60 do throwError "selected {selected} of 60"
  IO.println s!"PASS {count} constants including {thms} theorems. {selected} endpoints. Axioms {used}"

#check @ThreeBody.Space.Sides.Scatter.separated

