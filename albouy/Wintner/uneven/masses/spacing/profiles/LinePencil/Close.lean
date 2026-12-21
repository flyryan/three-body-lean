module

public import LinePencil.Twin

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}
variable {w : Label → ℝ} {a b c d e f : ℝ}

namespace Table
variable (h : Table m w u v p q a b c d e f)
include h

/-- The quadratic test killing the edges 03 and 12. -/
lemma inside :
    a*tilt 1 0 0 + c*tilt 1 0 ((q-p)/v) =
      d*tilt 1 0 (p/(1+u)) + e*tilt 1 0 (q/(u+v)) := by
  have hu:=h.hu
  have hv:=h.hv
  have r:=h.law (q/(1+u+v)) (p/u)
  have i : term 1 0 (q/(1+u+v)) (p/u) (1+u+v) (q/(1+u+v))=0 := by simp [term]
  have j : term 1 0 (q/(1+u+v)) (p/u) u (p/u)=0 := by simp [term]
  rw [i,j] at r
  have a' : (1+u+v)*u*(minor m w 0 1*term 1 0 (q/(1+u+v)) (p/u) 1 0) =
      -1*a*tilt 1 0 0 := by
    apply edge (k:=2) (l:=3) (by positivity) h.a01
    · simp only [LineMoment.lift,minor,Matrix.cons_val];ring
    rw [h.cof]
    simp only [weights,Matrix.cons_val]
    field_simp
    ring
  have c' : (1+u+v)*u*(minor m w 2 3*term 1 0 (q/(1+u+v)) (p/u) v ((q-p)/v)) =
      -1*c*tilt 1 0 ((q-p)/v) := by
    apply edge (k:=0) (l:=1) (by positivity) h.c23
    · simp only [LineMoment.lift,minor,Matrix.cons_val];ring
    rw [h.cof]
    simp only [weights,Matrix.cons_val]
    field_simp
    ring
  have d' : (1+u+v)*u*(minor m w 0 2*term 1 0 (q/(1+u+v)) (p/u) (1+u) (p/(1+u))) =
      1*d*tilt 1 0 (p/(1+u)) := by
    apply edge (k:=1) (l:=3) (by positivity) h.d02
    · simp only [LineMoment.lift,minor,Matrix.cons_val];ring
    rw [h.cof]
    simp only [weights,Matrix.cons_val]
    field_simp
    ring
  have e' : (1+u+v)*u*(minor m w 1 3*term 1 0 (q/(1+u+v)) (p/u) (u+v) (q/(u+v))) =
      1*e*tilt 1 0 (q/(u+v)) := by
    apply edge (k:=0) (l:=2) (by positivity) h.e13
    · simp only [LineMoment.lift,minor,Matrix.cons_val];ring
    rw [h.cof]
    simp only [weights,Matrix.cons_val]
    field_simp
    ring
  linear_combination a' + c' + d' + e' - (1+u+v)*u*r

end Table

end LinePencil
