module

public import LineHinge.Certificates

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open LinePack

/-- The target is the eighth power of a product of four different
linear functions. This identity controls every residue field extension. -/
def enough :=
  let t:=atom square 1 1
  let h:=atom square 60 1
  accepts eliminator (entries t h (scalar square 1)) (poly t) 1250

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
theorem checked : enough=true := by decide +kernel

theorem cases4 {K : Type} [Field K] [CharP K 67] {a b : K}
    (h : Satisfies a b 1) : a=0 ∨ a=1 ∨ a=2 ∨ a=35 := by
  have t:=gen₁ a b (s:=square) rfl
  have u:=gen₂ a b (s:=square) rfl
  have q:=(transfer t u sound_one h).conclude (poly_test t)
    (p:=eliminator) (n:=1250) checked
  simpa only [pow_eq_zero_iff (show 8≠0 by decide),mul_eq_zero,sub_eq_zero,
    or_assoc] using q

end

end LineHinge
