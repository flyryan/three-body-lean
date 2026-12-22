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
/-- Match the binary splitting of long Lean list literals. Each element is
a closed expression. Only the tail may refer to an enclosing let. -/
private meta def asList (ty : Expr) (xs : List Expr) : Expr :=
  let nil := mkApp (mkConst ``List.nil [0]) ty
  let cons := mkApp (mkConst ``List.cons [0]) ty
  let fold := fun (ys : List Expr) last => ys.foldr (mkApp2 cons) last
  let rec split : ℕ → List Expr → Expr → Expr
    | 0, ys, last => fold ys last
    | k + 1, ys, last =>
      if ys.length < 8 then fold ys last else
      let i := ys.length / 2
      .letE `y (mkApp (mkConst ``List [0]) ty)
        (split k (ys.drop i) last) (split k (ys.take i) (mkBVar 0)) false
  if xs.length < 32 then fold xs nil else split xs.length xs nil

open Lean in
private meta def signedTerms (ts : List Sparse.Term) : Expr :=
  asList (mkConst ``Sparse.Term) <| ts.map fun r =>
    let m := r.mode
    mkAppN (mkConst ``term) #[mkNatLit m.a, mkNatLit m.b,
      mkNatLit m.c, mkNatLit m.d, mkIntLit m.e, mkNatLit m.k, mkNatLit m.i.toNat,
      mkIntLit r.coeff.num, mkNatLit r.coeff.den]

open Lean in
private meta def encodeJet (x : Jet) : Expr :=
  let entries := x.series.data.map fun b =>
    mkApp2 (mkConst ``entry) (mkNatLit b.order) (signedTerms b.row.data)
  mkApp3 (mkConst ``tile) (mkIntLit x.error.num) (mkNatLit x.error.den)
    (asList (mkConst ``Band) entries)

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

local elab "witness%" key:str : term => do
  let some jets := inputs | Lean.throwError "order-five expansion failed"
  let some (_, x) := jets.find? (·.1 == key.getString)
    | Lean.throwError "unknown jet"
  return encodeJet x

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
