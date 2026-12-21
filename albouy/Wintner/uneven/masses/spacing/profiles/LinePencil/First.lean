module

public import LinePencil.Close
public import LinePencil.Far

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical
variable {u v p q : ℝ} {m w : Label → ℝ} {a b c d e f : ℝ}

def firstTerm (m w : Label → ℝ) (i j : Label) (x y : ℝ) :=
  minor m w i j*(term 1 0 0 0 x (y/x) - term 1 0 1 0 x (y/x))

lemma contribution {i j : Label} {x y z : ℝ} (hx : 0<x)
    (l : LineMoment.lift m w j-LineMoment.lift m w i=x^4*z)
    {r : ℝ} (g : minor m w i j*r=w i*w j*(LineMoment.lift m w j-LineMoment.lift m w i)) :
    firstTerm m w i j x y*r=w i*w j*z*x*y := by
  unfold firstTerm
  rw [mul_right_comm, g,l]
  unfold term tilt
  field_simp
  ring

def pairing (w : Label→ℝ) (u v p q b c d e f : ℝ) :=
    w 1*w 2*b*u*p+w 2*w 3*c*v*(q-p)+
    w 0*w 2*d*(1+u)*p+w 1*w 3*e*(u+v)*q+w 0*w 3*f*(1+u+v)*q

namespace Table
variable (h : Table m w u v p q a b c d e f)
include h

lemma opposite : Net u v a b c d e f := by
  have i:=h.inside
  have j:=h.outside
  simp only [tilt,zero_mul, add_zero,mul_one] at i j
  exact h.net i j

lemma first :
    firstTerm m w 1 2 u p+firstTerm m w 2 3 v (q-p)+
    firstTerm m w 0 2 (1+u) p+firstTerm m w 1 3 (u+v) q+
    firstTerm m w 0 3 (1+u+v) q=0 := by
  have i:=h.law 0 0
  have j:=h.law 1 0
  have g (s : ℝ) : term 1 0 s 0 1 0=0:=by simp [term]
  rw [g] at i j
  unfold firstTerm
  linear_combination i-j

lemma product : pairing w u v p q b c d e f=0 := by
  have hu:=h.hu
  have hv:=h.hv
  let r:=w 0*w 1*w 2*w 3
  have k:=congrArg (fun x => x*r) h.first
  simp only [add_mul,zero_mul] at k
  rw [contribution hu h.b12,contribution hv h.c23,
      contribution (by positivity) h.d02,contribution (by positivity) h.e13,
      contribution (by positivity) h.f03] at k
  · exact k
  all_goals simp only [minor,r,LineMoment.lift,Matrix.cons_val];ring

end Table

end LinePencil
