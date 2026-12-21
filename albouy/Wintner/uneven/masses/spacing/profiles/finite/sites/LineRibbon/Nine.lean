module

public import LineRibbon.Machine

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


def a9 : Form := [
  (-46708,[19,41]),(-38382,[23,53]),(-27016,[23,23,41]),(-23222,[13,23,41]),(-19336,[19,23,31]),
  (-14694,[13,53]),(-11188,[13,19,31]),(-10300,[13,13,13,43]),(-4572,[13,13,59]),
  (-3748,[13,13,17]),(-2346,[17,19]),(-1391,[23,23,23,31]),(-574,[13,23,23,31]),
  (74,[23,23,23,43]),(1620,[13,13,13,31]),(1818,[13,23,23,43]),(2028,[13,13,23,43]),
  (3618,[23,23,59]),(5642,[17,23,23]),(6973,[13,13,23,31]),(9630,[13,23,59]),(10210,[13,17,23]),
  (23646,[19,59]),(25466,[13,13,41]),(27698,[13,19,43]),(28244,[19,23,43])]

lemma a9_ok : fits 0 a9=true := by decide +kernel

def b9 : Form := [
  (-1533600,[13,149]),(-782640,[13,13,131]),(-567000,[163]),(-367020,[29,31]),(-253260,[43,67]),
  (-233730,[19,131]),(-129780,[17,71]),(-114300,[13,43,71]),(-110520,[13,61]),(-97200,[23,149]),
  (-68040,[73]),(-46620,[31,67]),(-37800,[59,71]),(-34920,[23,61]),(-1890,[23,23,131]),
  (-900,[23,43,71]),(12240,[23,31,71]),(31950,[13,23,131]),(37800,[43,83]),(86310,[23,127]),
  (317520,[29,43]),(380880,[41,71]),(601470,[13,127]),(624330,[31,83]),(633600,[139]),
  (853290,[13,31,71])]

lemma b9_ok : fits 1 b9=true := by decide +kernel

def c9 : Form := [
  (441000,[241])]

lemma c9_ok : fits 2 c9=true := by decide +kernel

def d9 : Form := [
  (-1164060,[13,43]),(-226800,[59]),(-152460,[17]),(-60300,[23,43]),(324450,[23,31]),
  (969120,[41]),(1251990,[13,31])]

lemma d9_ok : fits 0 d9=true := by decide +kernel

def e9 : Form := [
  (1323000,[131])]

lemma e9_ok : fits 1 e9=true := by decide +kernel

def formula9 := clk^1 * trans * (
  term a9 0 * clk^4 +
  term b9 1 * clk^2 +
  term c9 2 +
  term d9 0 * clk^2 * vert +
  term e9 1 * vert)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 15000000 in
theorem check9 : verify 6 33868800 formula9=true := by decide +kernel

theorem use9 {s : Data} {x : Positions} (e : Entry s) (w : Law s x)
    (a : s.a≠0) (b : s.wide≠0) {r u : ℝ} (h : r*u=s.wide) :
    conic (weigh r (lift s r) 0 a9)
      (weigh r (lift s r) 1 b9)
      (weigh r (lift s r) 2 c9)
      (weigh r (lift s r) 0 d9)
      (weigh r (lift s r) 1 e9) (s.a^2) u s.high=0 := by
  have z:=verified e w check9
  rw [formula9,eval_mul,eval_mul,eval_pow,clock,transverse] at z
  have m:=(mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ a) b)
  simp only [eval_add,eval_mul,eval_pow,clock,axial,eval_weigh s r u h a9_ok,
    eval_weigh s r u h b9_ok,
    eval_weigh s r u h c9_ok,
    eval_weigh s r u h d9_ok,
    eval_weigh s r u h e9_ok] at m
  unfold conic
  linear_combination m

end

end LineRibbon
