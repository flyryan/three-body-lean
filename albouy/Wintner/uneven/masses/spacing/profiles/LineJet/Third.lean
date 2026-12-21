module

public import LineJet.Second
public import LineJet.Nine

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open Expr Pattern
variable {E : Env} {s : Data} {x : Positions}

set_option maxRecDepth 3500
set_option maxHeartbeats 6800000

theorem high_cubic (h : Seeds E Pattern.high s) (w : Law s x) (a : E 5≠0) :
    Test.cubic E=0 := by
  have q:=high_quadratic h w a
  have t:=has_zero (n:=6) (y:=high9) h w high9_check
  simp only [high9,eval_add, eval_mul, eval_rat, eval_pow, atom5, atom13, atom17, atom19, atom7, atom37, atom29, atom31, atom43, atom11, atom41, atom23, atom47] at t
  rw [high_pitch h w a] at t
  push_cast at t
  suffices g : E 5*Test.cubic E=0 from
    (mul_eq_zero.mp g).resolve_left a
  unfold Test.cubic Test.cubic0 Test.cubic1 Test.cubic2 Test.cubic3
  have m : E 5*Test.rate E*(Test.quadratic E+29400*E 11)=0:=by rw [q,mul_zero]
  unfold Test.rate Test.quadratic Test.quad0 Test.quad1 Test.quad2 at m
  unfold Test.shift at t m
  linear_combination 88905600*t-3024*m

end LineJet
