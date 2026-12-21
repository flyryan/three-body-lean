module

public import LinePencil.Cofactor

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open LineSign
def tab (U V : ℝ) (r : Pencil.Row) : Label → ℝ :=
  ![Pencil.atPoint U V r.first,Pencil.atPoint U V r.next,
    Pencil.atPoint U V r.third,Pencil.atPoint U V r.last]
def useEdges (a b c d e f : ℝ) (m : Label → ℝ) : Label→ℝ :=
  ![m 1*a+m 2*b+m 3*c,m 2*d+m 3*e-m 0*a,m 3*f-m 0*b-m 1*d,
    -(m 0*c+m 1*e+m 2*f)]
def force (U V : ℝ) (n : ℕ) (m : Label → ℝ) :=
  useEdges (Pencil.atPoint U V (Pencil.e01 n)) (Pencil.atPoint U V (Pencil.e02 n))
    (Pencil.atPoint U V (Pencil.e03 n)) (Pencil.atPoint U V (Pencil.e12 n))
    (Pencil.atPoint U V (Pencil.e13 n)) (Pencil.atPoint U V (Pencil.e23 n)) m

def defect (U : ℝ) (y : Label → ℝ) := U*y 0-(1+U)*y 1+y 2
def check (U V : ℝ) (m : Label→ℝ) := defect U (force U V 0 m)
def ray (U V : ℝ) := tab U V Pencil.m

variable {U V : ℝ} {n : ℕ} {m y z : Label→ℝ}

lemma force_table (r : Pencil.Row) :
    tab U V (Pencil.force r n)=force U V n (tab U V r) := by
  simp only [tab,Pencil.force,Pencil.Read.add,Pencil.Read.mul,Pencil.Read.sub,
    Pencil.Read.neg,force,useEdges,Matrix.cons_val]

lemma check_defect (r : Pencil.Row) :
    Pencil.atPoint U V (Pencil.diff (Pencil.force r 0))=check U V (tab U V r) := by
  unfold check
  rw [←force_table]
  norm_num only [Pencil.diff,defect,tab,Matrix.cons_val,Pencil.Read.sub,Pencil.Read.mul,
    Pencil.Read.add,Pencil.Read.number,Pencil.Read.first,Nat.cast_one]

lemma force_linear {a b : ℝ} (h : ∀ i, m i=a*y i+b*z i) (i : Label) :
    force U V n m i=a*force U V n y i+b*force U V n z i := by
  rcases labels i with rfl|rfl|rfl|rfl <;>
    simp only [force,useEdges,Matrix.cons_val,h] <;> ring

lemma check_linear {a b : ℝ} (h : ∀ i, m i=a*y i+b*z i) :
    check U V m=a*check U V y+b*check U V z := by
  simp only [check,defect,force_linear h]
  ring

lemma force_scale {a : ℝ} (h : ∀ i, m i=a*y i) (i : Label) :
    force U V n m i=a*force U V n y i := by
  simpa only [zero_mul,add_zero] using
    (force_linear (U:=U) (V:=V) (n:=n) (m:=m) (a:=a) (b:=0) (y:=y) (z:=y)
      (fun j=>by rw [h,zero_mul,add_zero]) i)

end LinePencil
