import ThreeBody.SpaceLocalCrossing

/-!
Generate ordinary Cartesian data at the chosen series parameter q.
The integration receives the positions, velocities, masses, gravity,
precision and the signed schedule. Relative times are queried afterwards.
The tag -1 is the midpoint in physical time from the ordinary start to the
contact. The other tags are distances in physical time past contact.
-/
open ThreeBody.Space ThreeBody.Space.Enclosures ThreeBody.Space.Reading ThreeBody.Space.Local
open ThreeBody.Space.Arithmetic

namespace PassageCLI

def run (c : Circuit.Plan) (a : Example) (h : Genuine a) (q : ℚ) (hq : Offset q)
    (k n deg : ℕ) : IO Unit := do
  let start ← IO.monoMsNow
  let row := Local.sample a h c q hq k
  let ho := sample_valid a h c q hq k
  let req := a.sys.request row.x row.v ho row.time
  let d := req.initial.input
  let i := loadRow k d
  let p := loadParams k d
  let sign : ℚ := if q < 0 then 1 else -1
  IO.eprintln s!"cartesian pair={a.index.val} start={q} tE-36={⌊(requestTime k row.time).mid*10^36⌋} eE-6={p.energy.mid*10^6 / (2^k)} errbits={k-(largest (fun j => (output i j).rad)).log2} ms={(← IO.monoMsNow)-start}"
  let choices : List Choice := ⟨sign/1000000,24,8⟩ :: List.replicate n ⟨sign*16,deg,8⟩
  let some ys := evolve c k a.sys row.x row.v ho choices | throw <| IO.userError "step rejected"
  IO.println s!"start {a.index.val} {q} {k} {n} {deg}"
  for g in ys.segments, j in [:ys.segments.length] do
    let seed := endpoint g.cfg g.row
    let tm := seed.2.1.mid*10^40 / seed.2.2.mid
    IO.eprintln s!"step={j+1} length={g.length} bits={k-seed.2.1.rad.log2} tE-40={tm} ms={(← IO.monoMsNow)-start}"
    IO.println s!"step {j+1} {g.length} {seed.2.1.mid} {seed.2.2.mid} {seed.2.1.rad} {seed.2.2.rad}"
  let jobs : List (ℚ × ℕ × ℕ) := [(-1,26,88),(0,26,88),(1/10^6,12,59),(1/10^5,12,59),(1/20000,12,59),(1/10000,12,59)]
  for (rt,digits,depth) in jobs do
    let T := if rt < 0 then row.time.half else shiftTime row (sign*rt)
    let ε : ℚ := 1/10^digits
    let some v := locateAt k ys T ε depth | throw <| IO.userError s!"unresolved query {rt}"
    let xyz := answerAt k a.sys row.x row.v ho T ε v
    if rt != 0 && !separated ε xyz then throw <| IO.userError "unresolved separation"
    IO.eprintln s!"query {rt} eps={ε} ms={(← IO.monoMsNow)-start}"
    IO.println s!"answer {rt} {ε} {depth} {v.left} {v.right}"
    for w in [xyz.1,xyz.2.1,xyz.2.2] do
      IO.println s!"{w 0} {w 1} {w 2}"

end PassageCLI

def main (args : List String) : IO Unit := do
  let [which,whereAt,prec,working,places] := args | throw <| IO.userError "usage: RunPassage.lean (12|23|31|all) side(-/+/both) bits steps terms"
  let some k := prec.toNat? | throw <| IO.userError "bits"
  let some m := working.toNat? | throw <| IO.userError "step count"
  let some d := places.toNat? | throw <| IO.userError "terms"
  let some c := Arithmetic.Circuit.prepared? | throw <| IO.userError "circuit"
  let run := fun (a : Example) (h : Genuine a) => do
    if whereAt == "-" || whereAt == "both" then
      PassageCLI.run c a h (-(1/257)) (by constructor <;> norm_num) k m d
    if whereAt == "+" || whereAt == "both" then
      PassageCLI.run c a h (1/257) (by constructor <;> norm_num) k m d
  unless ["12","23","31","all"].contains which && ["-","+","both"].contains whereAt do
    throw <| IO.userError "case or side"
  if which == "12" || which == "all" then run pair₁ genuine₁
  if which == "23" || which == "all" then run pair₂ genuine₂
  if which == "31" || which == "all" then run pair₃ genuine₃
