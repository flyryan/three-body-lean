import ThreeBody.SpaceFlyoutShiftBatch

/-! # One validated polynomial per speed or energy

BITS ORDER ROUNDS p|e NUM DEN, then one or more tuples of
f|i LOWER_NUM UPPER_NUM DEN. f predicts the final signed spin interval.
i finds launch velocities given a final spin interval. -/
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
  | way::l::r::d::rest => do
    let den ← positive d
    let lo : ℚ := (← integer l : Int) / (den:ℚ)
    let hi : ℚ := (← integer r : Int) / (den:ℚ)
    if hi < lo then throw <| IO.userError "reversed endpoints"
    let a ← match way with
      | "f" => do
        if lo < -(1/100000) || hi > 1/100000 then
          throw <| IO.userError "launch outside [-1/100000,1/100000]"
        pure (readSpin f w n lo hi)
      | "i" => do
        if lo < -(1/200000) || hi > 1/200000 then
          throw <| IO.userError "signed spin outside [-1/200000,1/200000]"
        pure (readLaunch f w n i lo hi)
      | _ => throw <| IO.userError "expected f or i"
    IO.println s!"{mode} {q} {n} {N} {i} {way} {lo} {hi} {a.lo} {a.hi}"
    (← IO.getStdout).flush
    batch n N i mode q w f rest
  | _ => throw <| IO.userError "expected complete tuples"

def main (args : List String) : IO Unit := do
  let b::m::j::mode::u::d::rest := args |
    throw <| IO.userError "usage example: 192 6 6 p 1 1 f 0 0 1 i -1 -1 1000000"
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
