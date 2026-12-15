import ThreeBody.SpaceFlyoutWaveRun

/-! # Runtime controls for the implicit launch computation

These examples exercise the residual check, the rational domain tests and
the materialized power arrays. They are diagnostics for the implementation.
-/
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical

private def guardNone (tag : String) (q : Query) (n N : ℕ) : IO Unit := do
  if (q.run n N 3).isSome then throw <| IO.userError s!"accepted {tag}"
  IO.println s!"rejected {tag}"

def main : IO Unit := do
  let C : Config := ⟨⟨1,1⟩,4⟩
  let some v := Rates.build C | throw <| IO.userError "field"
  let P := Propose.make C v
  let some d := Propose.measure C v P | throw <| IO.userError "valid proposal"
  if verify C P != some d then throw <| IO.userError "validator mismatch"
  IO.println "accepted original, both validators agree"
  let changes : List (String × Series) := [
    ("empty",0),
    ("opposite",Series.scale (-1) P),
    ("missing leading band",⟨P.data.filter (·.order != 2)⟩),
    ("missing final band",⟨P.data.filter (·.order != C.order)⟩),
    ("constant",P + Series.term 0 1),
    ("extra mean",P + Series.term 2 1),
    ("odd",P + Series.term 2 (Row.atom {a:=1,i:=true})),
    ("negative power",P + Series.term 3 (Row.atom {e:= -1,b:=2})),
    ("angular",P + Series.term 4 (Row.atom {a:=2,k:=1})),
    ("tiny",P + Series.term 4 (Row.scale (1/2^512) (Row.atom {a:=2})))]
  for (tag,Q) in changes do
    if (Propose.measure C v Q).isSome then throw <| IO.userError s!"accepted {tag}"
    IO.println s!"rejected {tag}"
  guardNone "slow" (.speed (1-1/2^128)) 128 4
  guardNone "low energy" (.energy (-2/3-1/2^128)) 128 4
  guardNone "zero precision" (.speed 1) 0 4
  guardNone "zero order" (.speed 1) 128 0
  for q in [Query.speed 1,Query.energy (-2/3)] do
    let a := q.run 128 4 2
    if a.isNone || a != q.estimate 128 4 2 then throw <| IO.userError "memoization"
  IO.println "both domain endpoints accepted, original and accelerated arithmetic agree"
