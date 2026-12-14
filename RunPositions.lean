import ThreeBody.SpatialEndpointAnswer

/-! Position queries with rational physical input. See docs/Cartesian.md. -/

open ThreeBody.Space ThreeBody.Space.Enclosures

namespace CartesianCLI

def parse (word : String) : IO ℚ := do
  match word.splitOn "/" with
  | [s] =>
    let some n := s.toInt? | throw <| IO.userError s!"invalid integer {s}"
    return (n:ℚ)
  | [s,t] =>
    let some n := s.toInt? | throw <| IO.userError s!"invalid numerator {s}"
    let some k := t.toNat? | throw <| IO.userError s!"invalid denominator {t}"
    if k == 0 then throw <| IO.userError "zero denominator"
    return (n:ℚ) / (k:ℚ)
  | _ => throw <| IO.userError s!"invalid fraction {word}"

def triple (q : Array ℚ) (j : ℕ) : Search.Point := ![q[j]!,q[j+1]!,q[j+2]!]

def bodies (q : Array ℚ) (j : ℕ) : Search.Positions :=
  (triple q j,triple q (j+3),triple q (j+6))

inductive Mode where
  | bounded (limit : ℕ)
  | auto
  | screen
  | radial
  | endpoint (search : Option (ℕ × ℕ))
  | certified
  | forecast (terms : ℕ)
  | inspect (terms : ℕ)
  | future (bits limit : ℕ)

def report (line : String) (index : ℕ) (mode : Mode) : IO Unit := do
  let fields := (line.replace "\t" " " |>.splitOn " ").filter (!·.isEmpty)
  let needed := match mode with
    | .radial | .endpoint .. | .future .. => 22
    | _ => 24
  unless fields.length == needed do
    throw <| IO.userError s!"query {index} needs {needed} numbers, got {fields.length}"
  let q := (← fields.mapM parse).toArray
  let d : Problem := ⟨q[0]!,q[1]!,q[2]!,q[3]!,bodies q 4,bodies q 13⟩
  if h : d.Valid then
    if let .endpoint search := mode then
      let p := d.parameters h
      let e := p.energy d.X d.V
      let energy := match e with
        | .lt => "negative"
        | .eq => "zero"
        | .gt => "positive"
      let mark := match search with
        | none => d.outcome h
        | some (bits,limit) => d.assess h bits limit
      let verdict := match mark with
        | .impact => "impact"
        | .complete => "complete"
        | .beyond => "beyond"
      let date := if mark = .complete then "n/a"
        else if e == .eq then toString (d.parabolicDate h) else "formula"
      let threshold := if e == .lt then "n/a"
        else match p.speedLevel d.X d.V ((min 0 (p.relative d.X d.V))^2) with
          | .gt => "below"
          | .eq => "equal"
          | .lt => "above"
      IO.println s!"query {index} energy {energy} spin {d.spin h} inward {threshold} radial {p.radial d.X d.V} central {p.central d.X} date {date} result {verdict}"
      return
    if let .future bits limit := mode then
      let p := d.parameters h
      let nonneg := p.energy d.X d.V != .lt
      let endTime := if nonneg then toString (d.horizon h bits) else "n/a"
      let deficit := p.lacksSpeed d.X d.V 0
      let verdict := if d.completeFuture h bits limit then "complete" else "undecided"
      IO.println s!"query {index} nonnegative {nonneg} horizon {endTime} spin {d.spin h} speedDeficit {deficit} future {verdict}"
      return
    if let .radial := mode then
      let p := d.parameters h
      let status := match d.boundTest h with
        | none => "nonnegative"
        | some true => "collapse"
        | some false => "continues"
      IO.println s!"query {index} velocity {p.radial d.X d.V} central {p.central d.X} endpoint {status}"
      return
    let t := q[22]!
    let ε := q[23]!
    unless 0 < ε do throw <| IO.userError "position tolerance must be positive"
    if let .inspect n := mode then
      let p := d.parameters h
      let applies := p.energy d.X d.V != .lt && ThreeBody.Exact.Parameters.directed t (p.relative d.X d.V) < 0
      let estimate := if applies then toString (p.lowerTime d.X d.V n) else "n/a"
      let early := p.early d.X d.V t n
      let floor := if early then toString (p.earlyFloor d.X d.V t n) else "n/a"
      let verdict := if d.supported h t n then "guaranteed" else "undecided"
      IO.println s!"query {index} time {t} spin {d.spin h} quadratic {d.protectedTime h t} speedDeficit {p.lacksSpeed d.X d.V t} lower {estimate} early {early} floor {floor} verdict {verdict}"
      return
    if let .screen := mode then
      IO.println s!"query {index} time {t} spin {d.spin h} quadratic {d.protectedTime h t} guaranteed {d.guaranteed h t}"
      return
    let response := match mode with
      | .auto => d.run t ε 3
      | .bounded n => d.limited t ε n
      | .certified => d.certified h t ε
      | .forecast n => d.forecast h t ε n
      | .screen | .radial | .endpoint _ | .inspect _ | .future .. => none
    let some r := response |
      match mode with
      | .certified | .forecast _ => IO.println s!"inconclusive {index}"
      | .bounded n => IO.println s!"limit {index} {n}"
      | _ => IO.println s!"limit {index} 3"
      return
    let p := r.certificate
    unless (p.verify (ε/2)).isSome do throw <| IO.userError "packet failed recheck"
    IO.println s!"query {index} time {t} tolerance {ε} spin {d.spin h} terms {p.box.N} bits {p.box.k}"
    for v in [r.xyz.1,r.xyz.2.1,r.xyz.2.2] do
      IO.println s!"{v 0} {v 1} {v 2}"
  else throw <| IO.userError "positive masses and gravity and three distinct positions required"

end CartesianCLI

def main (args : List String) : IO Unit := do
  let (file,mode) ← (match args with
  | [file] => pure (file,.bounded 3)
  | [file,"auto"] => pure (file,.auto)
  | [file,"screen"] => pure (file,.screen)
  | [file,"radial"] => pure (file,.radial)
  | [file,"endpoint"] => pure (file,.endpoint none)
  | [file,"endpoint",b,l] => do
    let some bits := b.toNat? | throw <| IO.userError "expected nonnegative precision"
    let some limit := l.toNat? | throw <| IO.userError "expected a nonnegative search limit"
    pure (file,.endpoint (some (bits,limit)))
  | [file,"certified"] => pure (file,.certified)
  | [file,"future",b,l] => do
    let some bits := b.toNat? | throw <| IO.userError "expected horizon precision"
    let some limit := l.toNat? | throw <| IO.userError "expected level limit"
    pure (file,.future bits limit)
  | [file,"inspect",n] => do
    let some terms := n.toNat? | throw <| IO.userError "expected a nonnegative term count"
    pure (file,.inspect terms)
  | [file,"forecast",n] => do
    let some terms := n.toNat? | throw <| IO.userError "expected a nonnegative term count"
    pure (file,.forecast terms)
  | [file,n] => do
    let some limit := n.toNat? | throw <| IO.userError "expected auto, screen, radial, endpoint, certified or a level limit"
    pure (file,.bounded limit)
  | _ => throw <| IO.userError "usage: RunPositions.lean input.txt [auto | screen | radial | endpoint [bits limit] | certified | maximum-level | future bits limit | inspect terms | forecast terms]" : IO (String × CartesianCLI.Mode))
  let contents ← IO.FS.readFile file
  let mut index := 0
  for raw in contents.splitOn "\n" do
    let s := raw.trimAscii.toString
    unless s.isEmpty || s.startsWith "#" do
      index := index+1
      CartesianCLI.report s index mode
  if index == 0 then throw <| IO.userError "empty query file"
