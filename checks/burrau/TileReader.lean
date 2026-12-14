module

public import ThreeBody.SpaceNewtonRadixLedger
meta import Lean

open Lean ThreeBody.Space ThreeBody.Space.Newton ThreeBody.Space.Newton.Radix
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option pp.maxSteps 5000

/-- Make a natural-number literal from bytes. The input remains untrusted. -/
private meta def bytesNat (b : ByteArray) (i n : Nat) : Nat :=
  if _h : n ≤ 128 then Id.run do
    let mut v := 0
    for j in [0:n] do v := (v <<< 8) + b[i+j]!.toNat
    return v
  else
    let m := n/2
    (bytesNat b i m <<< (8*(n-m))) + bytesNat b (i+m) (n-m)
termination_by n
decreasing_by all_goals omega

-- Only literal naturals and constructors appear in the generated term.
private meta def tileValues (b : ByteArray) : Option (Array Expr) := Id.run do
  let mut vals := #[]
  let mut i := 0
  for _ in [:45] do
    if i+4 > b.size then return none
    let k := bytesNat b i 4
    i := i+4
    if i+k > b.size then return none
    vals := vals.push (mkRawNatLit (bytesNat b i k))
    i := i+k
  if i != b.size then return none
  return some vals

private meta def three (a b c : Expr) : MetaM Expr := do
  Lean.Meta.mkAppM ``Prod.mk #[a,← Lean.Meta.mkAppM ``Prod.mk #[b,c]]

private meta def nine (ns : Array Expr) (i : Nat) : MetaM Expr := do
  let w := fun j => mkApp2 (mkConst ``Word.mk) ns[i+2*j]! ns[i+2*j+1]!
  three (← three (w 0) (w 1) (w 2)) (← three (w 3) (w 4) (w 5)) (← three (w 6) (w 7) (w 8))

local elab "packedTile(" f:str ")" : term => do
  let x ← IO.FS.readBinFile f.getString
  let some ns := tileValues x | throwError "invalid tile encoding"
  let spec := mkApp4 (mkConst ``Spec.mk) ns[0]! ns[1]! ns[2]! ns[3]!
  return mkAppN (mkConst ``Tile.mk) #[spec,ns[4]!,ns[5]!,ns[6]!,← nine ns 7,← nine ns 25,
    ns[43]!,ns[44]!]
