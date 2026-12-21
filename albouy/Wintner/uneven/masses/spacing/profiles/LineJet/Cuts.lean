module

public import LineJet.Forms
public import LineJet.Wide

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open Expr Pattern
variable {E : Env} {s : Data} {x : Positions}

set_option maxRecDepth 3500
set_option maxHeartbeats 520000

theorem flat_pitch (h : Seeds E level s) (w : Law s x) (a : E 5≠0) :
    E 7= -E 37/4 := by
  have t:=has_zero h w level_seven
  simp only [flatSeven,eval_add, eval_mul, eval_rat, atom5, atom7, atom37] at t
  norm_num at t
  have e:=t.resolve_left a
  linear_combination 8*e

theorem flat_zero (h : Seeds E level s) (w : Law s x) (a : E 5≠0) :
    Test.flat E=0 := by
  have t:=has_zero h w level8_check
  simp only [level8, eval_add, eval_mul, eval_rat, eval_pow, atom5, atom7, atom13, atom17, atom19, atom37, atom29, atom31, atom43] at t
  rw [flat_pitch h w a] at t
  push_cast at t
  suffices g : E 5^2*Test.flat E=0 from
    (mul_eq_zero.mp g).resolve_left (pow_ne_zero _ a)
  unfold Test.flat
  linear_combination -4480*t

theorem high_pitch (h : Seeds E Pattern.high s) (w : Law s x) (a : E 5≠0) :
    E 7=Test.shift E := by
  have t:=has_zero h w high_seven
  simp only [seven,eval_sub, eval_add, eval_mul, eval_rat, eval_pow, atom5, atom17, atom19, atom7, atom37] at t
  push_cast at t
  suffices g : E 5*(E 7-Test.shift E)=0 from
    sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left a)
  unfold Test.shift
  linear_combination -9/7*t

end LineJet
