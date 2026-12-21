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

/-- The quadratic test killing the edges 02 and 13. -/
lemma outside :
    a*tilt 1 0 0 + c*tilt 1 0 ((q-p)/v) =
      f*tilt 1 0 (q/(1+u+v)) + b*tilt 1 0 (p/u) := by
  have hu:=h.hu
  have hv:=h.hv
  have r:=h.law (p/(1+u)) (q/(u+v))
  have i : term 1 0 (p/(1+u)) (q/(u+v)) (1+u) (p/(1+u))=0 := by simp [term]
  have j : term 1 0 (p/(1+u)) (q/(u+v)) (u+v) (q/(u+v))=0 := by simp [term]
  rw [i,j] at r
  have a' : (1+u)*(u+v)*(minor m w 0 1*term 1 0 (p/(1+u)) (q/(u+v)) 1 0) =
      -1*a*tilt 1 0 0 := by
    apply edge (k:=2) (l:=3) (by positivity) h.a01
    · simp only [LineMoment.lift,minor,Matrix.cons_val];ring
    rw [h.cof]
    simp only [weights,Matrix.cons_val]
    field_simp
    ring
  have c' : (1+u)*(u+v)*(minor m w 2 3*term 1 0 (p/(1+u)) (q/(u+v)) v ((q-p)/v)) =
      -1*c*tilt 1 0 ((q-p)/v) := by
    apply edge (k:=0) (l:=1) (by positivity) h.c23
    · simp only [LineMoment.lift,minor,Matrix.cons_val];ring
    rw [h.cof]
    simp only [weights,Matrix.cons_val]
    field_simp
    ring
  have b' : (1+u)*(u+v)*(minor m w 1 2*term 1 0 (p/(1+u)) (q/(u+v)) u (p/u)) =
      1*b*tilt 1 0 (p/u) := by
    apply edge (k:=0) (l:=3) (by positivity) h.b12
    · simp only [LineMoment.lift,minor,Matrix.cons_val];ring
    rw [h.cof]
    simp only [weights,Matrix.cons_val]
    field_simp
    ring
  have f' : (1+u)*(u+v)*(minor m w 0 3*term 1 0 (p/(1+u)) (q/(u+v)) (1+u+v) (q/(1+u+v))) =
      1*f*tilt 1 0 (q/(1+u+v)) := by
    apply edge (k:=1) (l:=2) (by positivity) h.f03
    · simp only [LineMoment.lift,minor,Matrix.cons_val];ring
    rw [h.cof]
    simp only [weights,Matrix.cons_val]
    field_simp
    ring
  linear_combination a' + c' + b' + f' - (1+u)*(u+v)*r

end Table

end LinePencil
