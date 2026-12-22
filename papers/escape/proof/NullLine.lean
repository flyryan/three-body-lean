import JetPulse
import Normal

/-! Rational differential equations on a split quadratic free line.
The two linear factors are the plus and minus planar components. -/
namespace Three.ZPlane
noncomputable section
open Polynomial
variable {E : Type*} [Field E] {D : E → E}

def track (d : Law D) : Jet E where
  atPair x y := D x=y
  one := d.one
  add a b := by rw [d.add,a,b]
  neg a := by rw [d.neg,a]
  mul a b := by rw [prodD d,a,b]
  atZero h := h.symm.trans d.zero

lemma two (d : Law D) : D 2 = 0 := by
  simpa only [one_add_one_eq_two,d.one,zero_add] using d.add 1 1

lemma rat_der (d : Law D) {x : E} (h : x∈(track d).ratios) : D x∈(track d).ratios := by
  obtain ⟨p,hp,b,hb,n,e⟩ := h
  have g := (track d).cross_derivative hp hb e (show (track d).atPair x (D x) from rfl)
  have j := (track d).line_ratio ((track d).lines.sub_mem
    ((track d).lines.mul_mem ((track d).der_mem hp) hb)
    ((track d).lines.mul_mem hp ((track d).der_mem hb)))
  rw [g] at j
  have l := (track d).line_ratio hb
  simpa only [mul_inv_cancel_right₀ (mul_ne_zero n n)] using (track d).ratios.mul_mem j
    ((track d).ratio_inv ((track d).ratios.mul_mem l l))

def split (x u y v : E) : E[X] := (C x + C u * X)*(C y + C v * X)

variable {x u y v : E}
structure Line (D : E → E) (x u y v : E) : Prop where
  law : Law D
  dx : D x=u
  dy : D y=v
  du : D u=0
  dv : D v=0
  nx : x≠0
  ny : y≠0
  nu : u≠0
  nv : v≠0
  cross : u*y-v*x≠0

namespace Line
variable (l : Line D x u y v)
include l

lemma mem : split x u y v∈(track l.law).lines :=
  (track l.law).lines.mul_mem ((track l.law).shift_mem l.dx l.du)
    ((track l.law).shift_mem l.dy l.dv)

lemma degree : (split x u y v).natDegree=2 := by
  have h : split x u y v=C (u*v)*X^2+C (u*y+v*x)*X+C (x*y) := by
    simp only [split,map_mul,map_add];ring
  rw [h]
  exact natDegree_quadratic (mul_ne_zero l.nu l.nv)

lemma root : (split x u y v).eval (-x/u)=0 := by
  simp only [split,eval_mul,eval_add,eval_C,eval_X]
  have : x+u*(-x/u)=0 := by field_simp [l.nu];ring
  rw [this,zero_mul]

lemma simple : (derivative (split x u y v)).eval (-x/u)≠0 := by
  convert l.cross using 1
  simp only [split,derivative_mul,map_add,derivative_C,derivative_X,
    eval_add,eval_mul,eval_zero,eval_one,eval_X,eval_C]
  field_simp [l.nu]
  ring

lemma stationary [CharZero E] {p} (r : p∈(track l.law).ratios)
    (h : D (x*y*(p*p))=0) : p=0 := by
  by_contra n
  let b := x*y*(p*p)
  have nb : b≠0 := mul_ne_zero (mul_ne_zero l.nx l.ny) (mul_ne_zero n n)
  have q : (split x u y v).eval 0=x*y := by simp [split]
  have m : x*y∈(track l.law).ratios := q ▸ (track l.law).line_ratio l.mem
  obtain ⟨a,b',g,e⟩ := (track l.law).square_on_line
    ((track l.law).lines.mul_mem l.mem ((track l.law).c_mem (x:=b) h))
    ((track l.law).ratios.mul_mem m r) (by rw [eval_mul,q,eval_C];dsimp [b];ring)
  have z := root_odd (p:=split x u y v) l.root l.simple g e
  rw [eval_C] at z
  exact nb z

variable [CharZero E] {W p : E}
lemma low (r : p∈(track l.law).ratios)
    (eq : 2*(x*y)*D p-(u*y+v*x)*p=2*W)
    (deg : D (D (D W))=0) : D (D W)=0 := by
  refine (track l.law).no_second _ l.mem l.degree r (b:=D p) rfl ?_
    (x:=W) (y:=D W) rfl rfl deg
  simp only [split,derivative_mul,map_add,derivative_C,derivative_X,
    eval_add,eval_mul,eval_zero,eval_one,eval_X,eval_C]
  linear_combination eq

end Line
end
end Three.ZPlane
