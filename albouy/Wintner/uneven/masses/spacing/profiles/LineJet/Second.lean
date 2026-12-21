module

public import LineJet.Cuts
public import LineJet.Eight

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open Expr Pattern
variable {E : Env} {s : Data} {x : Positions}

set_option maxRecDepth 3500
set_option maxHeartbeats 2500000

theorem high_quadratic (h : Seeds E Pattern.high s) (w : Law s x) (a : E 5≠0) :
    Test.quadratic E + 29400 * E 11=0 := by
  have t:=has_zero (n:=5) (y:=high8) h w high8_check
  simp only [high8,eval_add, eval_mul, eval_rat, eval_pow, atom5, atom13, atom17, atom19, atom7, atom37, atom29, atom31, atom43, atom11, atom41] at t
  rw [high_pitch h w a] at t
  push_cast at t
  suffices g : E 5*(Test.quadratic E+29400*E 11)=0 from
    (mul_eq_zero.mp g).resolve_left a
  unfold Test.quadratic Test.quad0 Test.quad1 Test.quad2
  unfold Test.shift at t
  linear_combination 176400*t

end LineJet
