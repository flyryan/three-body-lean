module

public import LineBridge.Read

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineSign.Pencil

def shift (x : Label→ℝ) := x 1-x 0
def side (U V : ℝ) (b : ℕ) := measure (W U V) (response U V b)
def ratio (U V : ℝ) (b : ℕ) := side U V b/(row3 U V*bump U V^(b-3))

lemma side_val (hu : 0<U) (b : ℕ) :
    atPoint U V (pair (M b))=side U V b := by
  rw [pair_val _ hu,row_val]
  rfl

lemma numerator1 (hu : 0<U) :
    atPoint U V Pencil.n*(xp U V*scale U V)= -defect U (response U V 1) := by
  have g:=Scheme.identified nValue U V
  change atPoint U V Pencil.n*atPoint U V nBot=atPoint U V nTop at g
  rw [nBot,nTop,Read.mul,Read.neg,diff_val,row_val,pv hu,stretch_v] at g
  exact g

lemma numerator2 (hu : 0<U) :
    atPoint U V Pencil.h*(xp U V*scale U V*bump U V)= -defect U (response U V 2) := by
  have g:=Scheme.identified hValue U V
  change atPoint U V Pencil.h*atPoint U V hBot=atPoint U V hTop at g
  rw [hBot,hTop,Read.mul,Read.mul,Read.neg,diff_val,row_val,pv hu,stretch_v,step_val] at g
  exact g

lemma slope1 : atPoint U V Pencil.z*(scale U V*bump U V)=
    shift (response U V 1)*size U V := by
  have g:=Scheme.identified zValue U V
  change atPoint U V Pencil.z*atPoint U V zBot=atPoint U V zTop at g
  rw [zBot,zTop,Read.mul,stretch_v,step_val,Read.mul,Read.sub,size_v] at g
  rw [←row_val]
  exact g

lemma slope2 : atPoint U V Pencil.nt*(scale U V*bump U V^2)=
    -shift (response U V 2)*size U V := by
  have g:=Scheme.identified ntValue U V
  change atPoint U V Pencil.nt*atPoint U V ntBot=atPoint U V ntTop at g
  rw [ntBot,ntTop,Read.mul,stretch_v,Read.pow,step_val,Read.mul,Read.sub,size_v] at g
  rw [←row_val,shift,neg_sub]
  exact g

lemma ratio_result (h : Site U V) {b : ℕ} {a : Scheme}
    (d : atPoint U V a*(side U V 3*bump U V^(b-3))=
      side U V b*atPoint U V r) :
    atPoint U V a=ratio U V b*atPoint U V r := by
  rw [ratio,div_mul_eq_mul_div,eq_div_iff (mul_ne_zero h.row3_ne (pow_ne_zero _ h.bump_pos.ne'))]
  exact d

lemma higher4 (h : Site U V) :
    atPoint U V Pencil.r4=ratio U V 4*atPoint U V r := by
  apply ratio_result h
  have g:=Scheme.identified r4Value U V
  change atPoint U V Pencil.r4*atPoint U V r4Bot=atPoint U V r4Top at g
  rw [r4Bot,r4Top,Read.mul,side_val h.left,step_val,Read.mul,side_val h.left] at g
  rw [show (4:ℕ)-3=1 by rfl,pow_one]
  exact g

lemma higher5 (h : Site U V) :
    atPoint U V Pencil.r5=ratio U V 5*atPoint U V r := by
  apply ratio_result h
  have g:=Scheme.identified r5Value U V
  change atPoint U V Pencil.r5*atPoint U V r5Bot=atPoint U V r5Top at g
  rw [r5Bot,r5Top,Read.mul,side_val h.left,Read.pow,step_val,Read.mul,side_val h.left] at g
  exact g

lemma higher6 (h : Site U V) :
    atPoint U V Pencil.r6=ratio U V 6*atPoint U V r := by
  apply ratio_result h
  have g:=Scheme.identified r6Value U V
  change atPoint U V Pencil.r6*atPoint U V r6Bot=atPoint U V r6Top at g
  rw [r6Bot,r6Top,Read.mul,side_val h.left,Read.pow,step_val,Read.mul,side_val h.left] at g
  exact g

end LineBridge
