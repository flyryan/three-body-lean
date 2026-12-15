import ThreeBody.SpaceFlyoutShiftDistance

/-! # Two launches for a prescribed late distance

BITS ORDER ROUNDS p|e NUM DEN, followed by one or more triples
LOWER_NUM UPPER_NUM DEN of positive distances. This mode insists on
two disjoint output intervals and prints the negative-spin branch first. -/
open ThreeBody.Space.Tidal.Shooting.Wave.Numerical
open ThreeBody.Space.Tidal.Shooting.Shift.Probe

private def integer (s : String) : IO Int := do
  let some i := s.toInt? | throw <| IO.userError "expected integer"
  return i

private def natural (s : String) : IO Nat := do
  let some n := s.toNat? | throw <| IO.userError "expected natural"
  return n

private def positive (s : String) : IO Nat := do
  let n ← natural s
  if n == 0 then throw <| IO.userError "expected positive integer"
  return n

private def batch (n N i : Nat) (mode : String) (q : ℚ) (w : Query) (f : Formula) :
    List String → IO Unit
  | [] => pure ()
  | l::r::d::rest => do
    let den ← positive d
    let lo : ℚ := (← integer l : Int) / (den:ℚ)
    let hi : ℚ := (← integer r : Int) / (den:ℚ)
    if hi < lo then throw <| IO.userError "reversed endpoints"
    let some (a,b) := disjoint f w n i lo hi |
      throw <| IO.userError "need 0 < lo ≤ hi ≤ 1/160000000000 and enough precision to separate both launches"
    IO.println s!"{mode} {q} {n} {N} {i} {lo} {hi} {a.lo} {a.hi} {b.lo} {b.hi}"
    (← IO.getStdout).flush
    batch n N i mode q w f rest
  | _ => throw <| IO.userError "expected complete triples"

def main (args : List String) : IO Unit := do
  let b::m::j::mode::u::d::rest := args |
    throw <| IO.userError "usage example: 192 6 6 p 1 1 1 1 1000000000000"
  let n ← positive b
  let N ← positive m
  let i ← natural j
  let den ← positive d
  let q : ℚ := (← integer u : Int) / (den:ℚ)
  let w ← match mode with
    | "p" => pure (Query.speed q)
    | "e" => pure (Query.energy q)
    | _ => throw <| IO.userError "expected p or e"
  if !w.valid then throw <| IO.userError "need p ≥ 1 or e ≥ −2/3"
  if rest.isEmpty then throw <| IO.userError "missing probes"
  let some f := prepare w n N | throw <| IO.userError "polynomial validation failed"
  batch n N i mode q w f rest
