module

public import LineRibbon.Machine

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


def v8 : Form := [
  (-1840,[13,41]),(-1252,[23,41]),(-914,[19,31]),(-672,[53]),(-437,[13,23,31]),(-186,[23,23,31]),
  (-167,[13,13,31]),(48,[23,23,43]),(198,[23,59]),(222,[13,23,43]),(252,[17,23]),(384,[13,17]),
  (552,[13,13,43]),(576,[13,59]),(1408,[19,43])]

lemma v8_ok : fits 0 v8=true := by decide +kernel

def f8 : Form := [
  (-8880,[13,131]),(-7200,[149]),(-720,[43,71]),(-720,[61]),(210,[23,131]),(3360,[127]),
  (5130,[31,71])]

lemma f8_ok : fits 1 f8=true := by decide +kernel

def u8 : Form := [
  (-7920,[43]),(11130,[31])]

lemma u8_ok : fits 0 u8=true := by decide +kernel

def formula8 := clk^2 * trans * (
  term v8 0 * clk^2 +
  term f8 1 +
  term u8 0 * vert)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 15000000 in
theorem check8 : verify 5 201600 formula8=true := by decide +kernel

theorem use8 {s : Data} {x : Positions} (e : Entry s) (w : Law s x)
    (a : s.a≠0) (b : s.wide≠0) {r u : ℝ} (h : r*u=s.wide) :
    plane (weigh r (lift s r) 0 v8) (weigh r (lift s r) 1 f8) (weigh r (lift s r) 0 u8) (s.a^2) u s.high=0 := by
  have z:=verified e w check8
  rw [formula8,eval_mul,eval_mul,eval_pow,clock,transverse] at z
  have m:=(mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ a) b)
  simp only [eval_add,eval_mul,eval_pow,clock,axial,eval_weigh s r u h v8_ok,
    eval_weigh s r u h f8_ok,
    eval_weigh s r u h u8_ok] at m
  unfold plane
  linear_combination m

end

end LineRibbon
