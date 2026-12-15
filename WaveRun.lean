import ThreeBody.SpaceFlyoutWaveRun

/-! # Estimate the unique transverse launch from speed or energy

Run with BITS ORDER ROUNDS, followed by one or more triples.
Each triple is p or e and a signed numerator and positive denominator.
The last two fields are the exact rational lower and upper bounds.
The endpoint theorem is Query.run_ok. Running this command evaluates
the proved algorithm with the Lean runtime. It does not generate a proof
term for the individual numerical result.
-/
open ThreeBody.Space.Tidal.Shooting.Wave.Numerical

private def batch (bits order rounds : Nat) : List String → IO Unit
  | [] => pure ()
  | mode::n::d::args => do
    let some a := n.toInt? | throw <| IO.userError "expected an integer numerator"
    let some b := d.toNat? | throw <| IO.userError "expected a positive denominator"
    if b == 0 then throw <| IO.userError "zero denominator"
    let q : ℚ := (a:ℚ)/(b:ℚ)
    let query ← match mode with
      | "p" => pure (Query.speed q)
      | "e" => pure (Query.energy q)
      | _ => throw <| IO.userError "expected p or e"
    if !query.valid then throw <| IO.userError "need p ≥ 1 or e ≥ −2/3"
    let some a := query.run bits order rounds |
      throw <| IO.userError "no certificate at these settings"
    IO.println s!"{mode} {q} {bits} {order} {rounds} {a.lo} {a.hi}"
    (← IO.getStdout).flush
    batch bits order rounds args
  | _ => throw <| IO.userError "expected complete triples"

def main (args : List String) : IO Unit := do
  let bits::order::rounds::rest := args |
    throw <| IO.userError "usage example: 192 6 5 p 1 1 e -1 2"
  let some b := bits.toNat? | throw <| IO.userError "invalid bit count"
  let some n := order.toNat? | throw <| IO.userError "invalid order"
  let some i := rounds.toNat? | throw <| IO.userError "invalid round count"
  if rest.isEmpty then throw <| IO.userError "missing measurements"
  batch b n i rest
