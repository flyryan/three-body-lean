module

public import LineRibbon.Machine

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


def h6 : Form := [
  (-35,[31]),(24,[43])]

lemma h6_ok : fits 0 h6=true := by decide +kernel

def formula6 := clk^2 * trans * (
  term h6 0)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 15000000 in
theorem check6 : verify 3 480 formula6=true := by decide +kernel

theorem use6 {s : Data} {x : Positions} (e : Entry s) (w : Law s x)
    (a : s.a≠0) (b : s.wide≠0) {r u : ℝ} (h : r*u=s.wide) :
    (weigh r (lift s r) 0 h6)=0 := by
  have z:=verified e w check6
  rw [formula6,eval_mul,eval_mul,eval_pow,clock,transverse] at z
  have m:=(mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ a) b)
  simp only [eval_weigh s r u h h6_ok,pow_zero,mul_one] at m
  exact m

end

end LineRibbon
