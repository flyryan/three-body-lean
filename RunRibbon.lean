import ThreeBody.SpatialRibbonVariation

/-! Verify all seven close passes for an interval of initial speeds. -/

open ThreeBody.Space ThreeBody.Space.Newton
open Newton.Ribbon
open Newton.Ribbon.SevenRun

namespace RibbonFile
def line (h : IO.FS.Handle) : IO (List String) := do
  let s ← h.getLine
  if s.isEmpty then throw <| IO.userError "missing line"
  return s.trimAscii.toString.splitOn " "

def header (h : IO.FS.Handle) : IO (ℕ × ℕ) := do
  let some [k,n] := (← line h).mapM String.toNat? | throw <| IO.userError "header"
  unless 96 ≤ k && k ≤ 2048 && 0 < n && n ≤ 10000 do throw <| IO.userError "limits"
  return (k,n)

def integers (h : IO.FS.Handle) : IO Local.Coeff := do
  let some z := (← line h).mapM String.toInt? | throw <| IO.userError "expected a nonempty integer polynomial"
  unless z.length ≤ 2048 do throw <| IO.userError "parameter degree"
  return z

def sheet (h : IO.FS.Handle) (k : ℕ) (extra : ℕ := 24) : IO (ℕ × Sheet) := do
  let tag::size::span ← line h | throw <| IO.userError "panel header"
  let some step := span.mapM String.toInt? | throw <| IO.userError "duration"
  let some n := size.toNat? | throw <| IO.userError "row count"
  let some j := tag.toNat? | throw <| IO.userError "label"
  unless 0 < n && n ≤ 2001 && 0 < step.length && step.length ≤ 2048 do
    throw <| IO.userError "row or parameter order"
  let mut rows := []
  let mut width := step.length
  let mut depth := 0
  for _ in [:18] do
    let mut tab := []
    let mut count := 0
    for i in [:n] do
      let r ← integers h
      width := max width r.length
      if r != [0] then count := i+1
      tab := r :: tab
    depth := max depth count
    rows := tab.reverse.take count :: rows
  let [a,b,c,d,e,f,g,r,i,d₁,d₂,d₃,v₁,v₂,v₃,w₁,w₂,w₃] := rows.reverse
    | throw <| IO.userError "tables"
  let S := 2*width+1
  let m := 2*((S+1)*depth+S)+8
  let L : Layout := ⟨2*k+48,S,1 <<< (k+extra),m⟩
  let optics := (Lens.mk d₁ v₁ w₁,Lens.mk d₂ v₂ w₂,Lens.mk d₃ v₃ w₃)
  return (j,⟨L,step,((a,b,c),(d,e,f),(g,r,i)),optics⟩)
end RibbonFile

namespace SevenSpeedCLI

/-- Export the proposals straight from the same Lean declarations used
in the test. The checker never reads the proposed coefficients from disk. -/
def exportRows : IO Unit := do
  for i in List.finRange 7 do
    let row := ThreeBody.Seven.data i
    let p := (Nominal.proposed i).label
    let label := match p with | .bc => 23 | .ac => 13 | .ab => 12
    IO.println s!"{label} {row.time.radius} {row.distance.radius}"
    for o in [row.time,row.distance] do
      IO.println (String.intercalate " " ((o.head::o.tail).map toString))

def multiplier (k : ℕ) := 2^(k-96)
def radiusAt (p : ℕ) := 1/(2:ℚ)^p

open ThreeBody.Space.Local
private def test (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"unexpected outcome, {name}"
  IO.println s!"PASS {name}"

private def masks : IO Unit := do
  let L : Layout := ⟨9,10,8,24⟩
  for i in [:37] do
    let c : ℤ := (i:ℤ)-18
    let expect := decide (-8 ≤ c ∧ c < 8)
    let g := Ribbon.Code.rect 9 10 [[2,-5],[0,c,4]]
    unless L.accepts g == expect do throw <| IO.userError s!"signed mask failed at {c}"
  IO.println "PASS signed coefficients -18..18, including both endpoints of [-8,7]"
  let z := Ribbon.Code.row 9 [0,1]
  let u := Ribbon.Code.const 512
  test "reject coefficient equal to the radix" (u.word == z.word && L.accepts z && !(L.accepts u))
  test "negative radix alias rejected" (!(L.accepts (Ribbon.Code.const (-512))))
  test "too many places" (!({ L with places := 2 } : Layout).accepts z)
  test "overlapping parameters" (!({ L with stride := 1 } : Layout).accepts z)

-- The added term is x (1-x²) t² (1-t)², zero on the two time edges
-- with zero derivative there, and zero for x=-1,0,1 at ALL times.
private def spoil (S : ℤ) : Table → Table
  | a::b::c::d::e::r =>
    let z : Coeff := [0,S,0,-S]
    [a,b,plus c z,minus d (times 2 z),plus e z] ++ r
  | f => f

private def firstEvent (h : IO.FS.Handle) (k n : ℕ) (clock : Coeff) : IO (Sheet × Coeff) := do
  let mut atT := clock
  for _ in [1:n] do
    let (j,g) ← RibbonFile.sheet h k
    if j == 1 then return (g,atT)
    if j != 0 then throw <| IO.userError "wrong first mark"
    atT := plus atT g.span
  throw <| IO.userError "missing initial mark"

def challenge (path : String) : IO Unit := do
  masks
  let h ← IO.FS.Handle.mk path .read
  let (k,n) ← RibbonFile.header h
  let (0,g) ← RibbonFile.sheet h k | throw <| IO.userError "first panel"
  let C := settings (multiplier k) (radiusAt 256)
  let b := seed (multiplier k) (radiusAt 256)
  let ts := targets (multiplier k)
  let p::qs := ts | throw <| IO.userError "targets"
  let s : State := ⟨b,ts⟩
  let some r := purchase C b g | throw <| IO.userError "base step failed"
  test "real first panel" (quiet C g r)
  test "extra mark" (consume C b ⟨g,true⟩ r ts).isNone
  test "nonpositive denominator" (purchase C {b with den := [0]} g).isNone
  test "excess starting noise" (purchase C {b with eq := 1} g).isNone
  test "missing last mark" (!doneAt C 0 s)
  test "wrong final time" (!doneAt C 12 ⟨b,[]⟩)
  test "empty trajectory" (!accepts C b ts 12 [])
  let q := g.optics.1
  let y := spoil C.size q.factor
  test "corruption invisible at time boundaries"
    (left y == left q.factor && right y == right q.factor &&
      left (diff y) == left (diff q.factor) && right (diff y) == right (diff q.factor))
  let g' := {g with optics := ({q with factor := y},g.optics.2)}
  test "interior corruption rejected" (!g'.test C.model C.size)
  test "mistyped masses" (!g.test ⟨4,3,5⟩ C.size)
  test "small mask" (!({g with layout := {g.layout with bias := 1}} : Sheet).test C.model C.size)
  -- Isolate the locator checks at the first marked panel. This is only a unit
  -- test with reserved motion error. A full run must also verify earlier steps.
  let (m,atT) ← firstEvent h k n g.span
  let base := {b with clock := atT}
  let a : ℚ := 1/2^200
  let R : Bill := ⟨a,a⟩
  test "mark 1 readout" (confirmed C base m R p)
  test "omitted mark" (!quiet C m R)
  test "no prediction available" (consume C base ⟨m,true⟩ R []).isNone
  test "prediction reordered" (consume C base ⟨m,true⟩ R qs).isNone
  test "wrong pair" (!confirmed C base m R {p with label := .ac})
  test "insufficient motion accuracy" (!confirmed C base m ⟨1/2^75,1/2^75⟩ p)
  test "one integer clock unit shifted" (!confirmed C base m R {p with time := plus p.time [1]})
  test "distance polynomial altered in interior"
    (!confirmed C base m R {p with dist := plus p.dist [0,(1:ℤ) <<< (k-85),0,-((1:ℤ) <<< (k-85))]})
  test "time tolerance shrunk" (!confirmed C base m R {p with et := p.et/2})
  test "distance tolerance shrunk" (!confirmed C base m R {p with ed := p.ed/1024})

def checkFile (path : String) (p a : ℕ) : IO Unit := do
  unless 16 ≤ p && p ≤ 2048 && a ≤ 64 do throw <| IO.userError "invalid error exponents"
  let h ← IO.FS.Handle.mk path .read
  let (k,n) ← RibbonFile.header h
  let m := multiplier k
  let r := radiusAt p
  let C := settings m r
  unless 0 < m && 0 < r && r ≤ 1/65536 && C.size = 2^k do
    throw <| IO.userError "invalid scale or input tolerance"
  let mut s := beginState m r
  let mut peak := 0
  let mut sum := 0
  let t₀ ← IO.monoMsNow
  for i in [:n] do
    let (j,g) ← RibbonFile.sheet h k a
    unless j = 0 || (j ≤ 7 && j = 8 - s.1.todo.length) do
      throw <| IO.userError s!"unexpected event number {j} at step {i+1}"
    let some next ← pure (nextState m r s ⟨g,j != 0⟩)
      | throw <| IO.userError s!"failed step {i+1}, mark {j}"
    s := next
    let width := g.layout.bits * g.layout.places
    peak := max peak width
    sum := sum + width
    if i == 0 || j != 0 || (i+1)%10 == 0 || i+1 == n then
      IO.eprintln s!"checked {i+1} of {n}, mark {j}, events left {s.1.todo.length}, ms={(← IO.monoMsNow)-t₀}"
  unless (← h.getLine).isEmpty do throw <| IO.userError "trailing polynomial data"
  unless finish m r s do throw <| IO.userError "wrong endpoint, missing event or missing separator"
  let bs := s.2.reverse
  let separates := divides C.size (seed m r).clock (targets m) 12
  let early (i : ℕ) := if i == 1 then (1:ℚ) else sevenCuts i
  if separates bs early || separates (bs.map fun b => {b with wide := false}) sevenCuts ||
      separates bs.dropLast sevenCuts then
    throw <| IO.userError "accepted an invalid separator test"
  IO.println s!"accepted {n} steps, 7 visits, 14 predictions, time 0 to 12"
  IO.println s!"scale 2^{k} input radius 2^-{p} padding {a} separation {C.away}"
  IO.println s!"final bounds {s.1.base.eq} {s.1.base.ev}"
  IO.println s!"integer widths {peak} {sum} masks {18*n}"
  IO.println "rejected 3 altered separator checks"

/-- Run this on exactly the same polynomial file as the first pass. -/
def sensitivity (path : String) (p a z : ℕ) : IO Unit := do
  unless 16 ≤ p && p ≤ 2048 && a ≤ 64 && 14 ≤ z && z ≤ 64 do
    throw <| IO.userError "invalid input, padding or sensitivity exponents"
  let h ← IO.FS.Handle.mk path .read
  let (k,n) ← RibbonFile.header h
  let m := multiplier k
  let r := radiusAt p
  let C := settings m r
  let η : ℚ := 1 / 10^z
  unless 0 < m && 0 < r && r ≤ 1/65536 && C.size = 2^k do
    throw <| IO.userError "invalid scale or input tolerance"
  let mut state := firstVariation m r
  let start ← IO.monoMsNow
  for i in [:n] do
    let (j,g) ← RibbonFile.sheet h k a
    unless j = 0 || (j ≤ 7 && j = 8 - state.remaining.length) do
      throw <| IO.userError s!"wrong event index at step {i+1}"
    let w : Piece := ⟨g,j != 0⟩
    let some bill ← pure (charge m r η state w)
      | throw <| IO.userError s!"failed sensitivity test at step {i+1}, mark {j}"
    if j != 0 then
      let t::_ := state.remaining | throw <| IO.userError "unexpected event"
      let upper (s : ℚ) : ℤ := ⌈s*10^22⌉
      let dt := upper (Sec.timeFee C i g bill t)
      let dd := upper (Sec.distFee C i g bill t)
      IO.println s!"visit {j} time {dt} distance {dd} in units of 10^-22"
      if Sec.Zoom C i g bill t 0 then throw <| IO.userError "zero slack accepted"
    state := advance state w bill
    if i == 0 || j != 0 || (i+1)%25 == 0 || i+1 == n then
      IO.eprintln s!"checked {i+1} of {n}, events left {state.remaining.length}, ms={(←IO.monoMsNow)-start}"
  unless (← h.getLine).isEmpty do throw <| IO.userError "trailing polynomial data"
  unless accepted (some state) do throw <| IO.userError "not enough events"
  IO.println s!"sensitivity accepted {n} steps scale 2^{k} input 2^-{p} padding {a} tolerance {η}"
  IO.println "rejected seven zero allowances, requires ordinary acceptance of the same file"

end SevenSpeedCLI

def main (args : List String) : IO Unit := do
  match args with
  | ["sensitivity",path] => SevenSpeedCLI.sensitivity path 256 24 14
  | ["table"] => SevenSpeedCLI.exportRows
  | ["challenge",path] => SevenSpeedCLI.challenge path
  | [path] => SevenSpeedCLI.checkFile path 256 24
  | [path,p,a] => do
    let some u := p.toNat? | throw <| IO.userError "expected input error exponent"
    let some v := a.toNat? | throw <| IO.userError "expected padding bits"
    SevenSpeedCLI.checkFile path u v
  | _ => throw <| IO.userError "usage: RunRibbon.lean table | challenge file | sensitivity file | file [inputBits padding]"
