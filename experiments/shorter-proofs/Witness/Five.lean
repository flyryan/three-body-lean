module

public import ThreeBody.SpaceFlyoutReduceSeal
meta import ThreeBody.SpaceFlyoutReduceSeal
/-! # Elaboration of rational jets as literal lists

Only the witness is synthesized. Downstream equations are still checked by
the kernel against explicit rational coefficients.
-/
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

open Lean in
private meta def encodeJet (x : Jet) : MacroM (TSyntax `term) := do
  let emit (n : ℕ) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩
  let sign (z : ℤ) : MacroM (TSyntax `term) :=
    if z < 0 then let n := emit z.natAbs; `((-$n)) else pure (emit z.natAbs)
  let entries ← x.series.data.toArray.mapM fun b => do
    let terms ← b.row.data.toArray.mapM fun r => do
      let m := r.mode
      let e ← sign m.e
      let n ← sign r.coeff.num
      `((term $(emit m.a) $(emit m.b) $(emit m.c) $(emit m.d) $e
           $(emit m.k) $(emit m.i.toNat) $n $(emit r.coeff.den)))
    `((entry $(emit b.order) [$terms,*]))
  let cost ← sign x.error.num
  `(tile $cost $(emit x.error.den) [$entries,*])

/-- Both Newton iterations, with opposite displacements of the inner bodies. -/
private meta def branch (C : Config) (side : String) (a : Jet) :
    Option (List (String × Jet)) := do
  let D := Jet.normSix C a
  let q := Jet.improve C D (C.order.log2 + 1)
  let force ← Jet.attempt C a q
  return [(side ++ "Base", a), (side ++ "Norm", D), (side ++ "Root", Jet.pure q),
    (side ++ "Res", Jet.residual C a q), (side ++ "Sq", Jet.sqr C (Jet.pure q)),
    (side ++ "Force", force)]

/-- Keep each term of the derivative along the eight components of the field. -/
private meta def inputs : Option (List (String × Jet)) := do
  let C : Config := ⟨⟨1, 1⟩, 5⟩
  let g := Jet.ratio C
  let lo ← branch C "lo" (Jet.rat 1 - g)
  let hi ← branch C "hi" (Jet.rat 1 + g)
  let h ← Exterior.construct C
  let v ← Rates.build C
  let P := Propose.make C v
  let axes : List (String × Sparse.Axis) := [("turn", .turn), ("work", .work), ("left", .left), ("right", .right),
    ("barLeft", .barLeft), ("barRight", .barRight), ("range", .range), ("pace", .pace)]
  let terms := axes.flatMap fun (name, j) =>
    let w := v.component j
    [(name, w), ("u" ++ name, Jet.mul C (Jet.pure (P.diff j)) w)]
  return lo ++ hi ++ [("F", h.F), ("G", h.G), ("torque", v.force),
    ("poly", Jet.pure P), ("compress", Jet.pure (compress P))] ++ terms ++
      [("rem", P.residual C v)]

local macro "witness%" key:str : term => do
  let some jets := inputs | Lean.Macro.throwError "order-five expansion failed"
  let some (_, x) := jets.find? (·.1 == key.getString)
    | Lean.Macro.throwError "unknown jet"
  encodeJet x

@[expose] public section

def conf : Config := ⟨⟨1,1⟩,5⟩

theorem ordered : 0 < conf.order := by decide +kernel

def lloBase : Jet := witness% "loBase"
def lloNorm : Jet := witness% "loNorm"
def lloRoot : Jet := witness% "loRoot"
def lloRes : Jet := witness% "loRes"
def lloSq : Jet := witness% "loSq"
def lloForce : Jet := witness% "loForce"

def lhiBase : Jet := witness% "hiBase"
def lhiNorm : Jet := witness% "hiNorm"
def lhiRoot : Jet := witness% "hiRoot"
def lhiRes : Jet := witness% "hiRes"
def lhiSq : Jet := witness% "hiSq"
def lhiForce : Jet := witness% "hiForce"

def lF : Jet := witness% "F"
def lG : Jet := witness% "G"
def ltorque : Jet := witness% "torque"
def lpoly : Jet := witness% "poly"
def lcompress : Jet := witness% "compress"

def lturn : Jet := witness% "turn"
def lwork : Jet := witness% "work"
def lleft : Jet := witness% "left"
def lright : Jet := witness% "right"
def lbarLeft : Jet := witness% "barLeft"
def lbarRight : Jet := witness% "barRight"
def lrange : Jet := witness% "range"
def lpace : Jet := witness% "pace"

def luturn : Jet := witness% "uturn"
def luwork : Jet := witness% "uwork"
def luleft : Jet := witness% "uleft"
def luright : Jet := witness% "uright"
def lubarLeft : Jet := witness% "ubarLeft"
def lubarRight : Jet := witness% "ubarRight"
def lurange : Jet := witness% "urange"
def lupace : Jet := witness% "upace"

def lrem : Jet := witness% "rem"

end
end ThreeBody.Space.Tidal.Shooting.Reduce.Five
