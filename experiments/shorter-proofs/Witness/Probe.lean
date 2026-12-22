module

public import ThreeBody.SpaceFlyoutReduceSeal
meta import ThreeBody.SpaceFlyoutReduceSeal
meta import Lean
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

local macro "jetLo%" : term => do
  let c : Config := ⟨⟨1,1⟩,5⟩
  encodeJet (Jet.rat 1 - Jet.ratio c)

@[expose] public def copyLo : Jet := jetLo%

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
