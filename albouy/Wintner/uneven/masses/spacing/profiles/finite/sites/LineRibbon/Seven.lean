module

public import LineRibbon.Machine

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


def s7 : Form := [
  (-172,[13,31]),(-132,[41]),(-45,[23,31]),(8,[23,43]),(20,[17]),(30,[59]),(158,[13,43])]

lemma s7_ok : fits 0 s7=true := by decide +kernel

def b7 : Form := [
  (-150,[131])]

lemma b7_ok : fits 1 b7=true := by decide +kernel

def formula7 := clk^1 * trans * (
  term s7 0 * clk^2 +
  term b7 1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 15000000 in
theorem check7 : verify 4 4800 formula7=true := by decide +kernel

theorem use7 {s : Data} {x : Positions} (e : Entry s) (w : Law s x)
    (a : s.a≠0) (b : s.wide≠0) {r u : ℝ} (h : r*u=s.wide) :
    linear (weigh r (lift s r) 0 s7) (weigh r (lift s r) 1 b7) (s.a^2) u=0 := by
  have z:=verified e w check7
  rw [formula7,eval_mul,eval_mul,eval_pow,clock,transverse] at z
  have m:=(mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ a) b)
  simp only [eval_add,eval_mul,eval_pow,clock,eval_weigh s r u h s7_ok,
    eval_weigh s r u h b7_ok] at m
  unfold linear
  linear_combination m

end

end LineRibbon
