module

public import LineBridge.Exact
public import LinePencil.Ordered

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

structure Site (U V : ℝ) : Prop where
  left : 0<U
  right : 1<V
  full : ∀ i,W U V i≠0

lemma Site.pos (h : Site U V) : 0<V := one_pos.trans h.right

def scale (U V : ℝ) := base U V*size U V^2

lemma Site.scale_pos (h : Site U V) : 0<scale U V :=
  mul_pos (base_pos h.left h.pos) (sq_pos_of_pos (size_pos h.left h.pos))
lemma Site.bump_pos (h : Site U V) : 0<bump U V :=
  mul_pos (mul_pos (base_pos h.left h.pos) h.left) h.pos
lemma Site.xp_ne (h : Site U V) : xp U V≠0 := (steeper h.left h.pos).ne

def measure (w x : Label→ℝ) := w 0*x 0+w 1*x 1+w 2*x 2+w 3*x 3
def response (U V : ℝ) (b : ℕ) := force U V b (ray U V)
def row3 (U V : ℝ) := measure (W U V) (response U V 3)

open LineSign.Pencil
lemma step_val : atPoint U V step=bump U V := by
  norm_num only [Pencil.step,height,bump,base,Read.mul,Read.add,Read.first,Read.second,Read.number,Nat.cast_one]

lemma row_val (b : ℕ) : tab U V (M b)=response U V b := force_table _

lemma diff_val (a : Pencil.Row) : atPoint U V (diff a)=defect U (tab U V a) := by
  norm_num only [Pencil.diff,defect,tab,Matrix.cons_val,Read.sub,Read.mul,Read.add,Read.number,Read.first,Nat.cast_one]

lemma pair_val (a : Pencil.Row) (hu : 0<U) :
    atPoint U V (pair a)=measure (W U V) (tab U V a) := by
  rw [←weights_tab hu]
  simp only [Pencil.pair,measure,tab,Matrix.cons_val,Read.add,Read.mul]

lemma center_val : defect U (response U V 0)=0 := by
  rw [←row_val,←diff_val]
  exact Scheme.zero center U V

lemma unmeasured (h : Site U V) {b : ℕ} (g : b≤2) :
    measure (W U V) (response U V b)=0 := by
  rw [←row_val,←pair_val _ h.left]
  rcases show b=0 ∨ b=1 ∨ b=2 by omega with rfl|rfl|rfl
  · exact Scheme.zero even0 U V
  · exact Scheme.zero even1 U V
  · exact Scheme.zero even2 U V

lemma det_val (hu : 0<U) :
    atPoint U V determinant=(V-1)*atPoint U V Pencil.t*atPoint U V r*size U V^4*LinePencil.prod (W U V) := by
  rw [←weights_tab hu]
  norm_num only [determinant,Read.mul,Read.sub,Read.second,Read.pow,Read.number,Nat.cast_one,
    size_v,LinePencil.prod,tab,Matrix.cons_val]

lemma Site.row3_ne (h : Site U V) : row3 U V≠0 := by
  have g : atPoint U V (pair (M 3)-determinant)=0:=Scheme.zero odd3 U V
  rw [Read.sub,pair_val _ h.left,row_val,sub_eq_zero,det_val h.left] at g
  have t₁:=Read.pos plain_t (Gates.positive h.left h.pos)
  have r₁:=Read.pos plain_r (Gates.positive h.left h.pos)
  have g₁:=size_pos h.left h.pos
  have c:=sub_pos.mpr h.right
  unfold row3
  rw [g]
  exact mul_ne_zero (by positivity) (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (h.full 0) (h.full 1)) (h.full 2)) (h.full 3))

end LineBridge
