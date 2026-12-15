import ThreeBody.SpaceFlyoutPeriCounts

/-! # Collision-free launch intervals

Use B BITS ORDER ROUNDS then speed or energy queries in triples.
The output fields are query kind and value, B, bits, order, rounds, the
common center numerator i, denominator d and the zero-based pass cutoff.
The guarantee covers all real velocities k with |d k - i| ≤ 2.
This runner uses the fast option only. It reports insufficient precision
instead of attempting the slower total method.
-/
open ThreeBody.Space.Tidal.Shooting.Wave.Numerical
open ThreeBody.Space.Tidal.Shooting.Depth

private def batch (req bits order rounds : Nat) : List String → IO Unit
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
    let some i := Demand.fast query req ⟨bits,order,rounds⟩ |
      throw <| IO.userError "insufficient precision at these settings"
    IO.println s!"{mode} {q} {req} {bits} {order} {rounds} {i} {(2^(req+8):Nat)} {cutoff req}"
    (← IO.getStdout).flush
    batch req bits order rounds args
  | _ => throw <| IO.userError "expected complete triples"

def main (args : List String) : IO Unit := do
  let req::bits::order::rounds::rest := args |
    throw <| IO.userError "usage example: 28 192 6 6 p 1 1 e -1 2"
  let some j := req.toNat? | throw <| IO.userError "invalid request"
  if j < 8 then throw <| IO.userError "request B must be at least 8"
  let some b := bits.toNat? | throw <| IO.userError "invalid bit count"
  let some n := order.toNat? | throw <| IO.userError "invalid order"
  let some i := rounds.toNat? | throw <| IO.userError "invalid round count"
  if rest.isEmpty then throw <| IO.userError "missing measurements"
  batch j b n i rest
