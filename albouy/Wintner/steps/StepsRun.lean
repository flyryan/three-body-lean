import StepTest.Verdict

/-!
For four masses and the six **squared** relative speeds AB AC AD BC BD CD.
The mathematical theorem is StepTest.answer_ok. Parsing, printing and any
particular interpreter run are separate from the theorem.
-/

open Survey Compass

private def rational? (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [n,d] =>
    let a ← n.toInt?
    let b ← d.toNat?
    guard (0 < b)
    return (a:ℚ) / (b:ℚ)
  | [t] =>
    match t.splitOn "." with
    | [n] => return ((← n.toInt?):ℚ)
    | [n,f] =>
      let a ← n.toInt?
      let b ← f.toNat?
      let r : ℚ := (b:ℚ) / 10^f.length
      return if n.startsWith "-" then (a:ℚ)-r else (a:ℚ)+r
    | _ => none
  | _ => none

private def interpret : Verdict → String
  | .badMass => "badMass  All four masses must be positive."
  | .noFlatDiagram => "noFlatDiagram  These six squares cannot come from four coplanar velocities."
  | .repeatedLine => "repeatedLine  Repeated collinear velocities are outside this test."
  | .yes => "yes  A future motion with a turning plane exists."
  | .centralGap => "centralGap  Central, asymmetric and outside the equal-step case. This test is inconclusive."
  | .no => "no  No future motion with a turning plane has these data."

private def check (fields : List String) : IO Unit := do
  let some [a,b,c,d,ab,ac,ad,bc,bd,cd] := fields.mapM rational? |
    throw <| IO.userError "Expected ten integers, fractions or finite decimals."
  IO.println (interpret (StepTest.answer (Input.build a b c d ab ac ad bc bd cd)))

def main (args : List String) : IO Unit := do
  match args with
  | ["--stdin"] =>
    let stream ← IO.getStdin
    repeat
      let row ← stream.getLine
      if row.isEmpty then break
      let items := (row.trimAscii.toString.splitOn " ").filter (· != "")
      unless items.isEmpty do check items
  | ["--help"] =>
    IO.println "StepsRun.lean mA mB mC mD AB² AC² AD² BC² BD² CD²"
    IO.println "Use --stdin for one space-separated case per line."
    IO.println "AB² means the square of the relative speed of A and B at infinity."
  | _ => check args
