module

public import LineMoment.Table

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}
variable {w : Label → ℝ} {a b c d e f : ℝ}

/-! Only test the quadratic factors, without a third power of the slope. -/
def balance (m w : Label→ℝ) (u v p q : ℝ) :=
  ∀ α β : ℝ,
    minor m w 0 1*term 1 0 α β 1 0 +
    minor m w 1 2*term 1 0 α β u (p/u) +
    minor m w 2 3*term 1 0 α β v ((q-p)/v) +
    minor m w 0 2*term 1 0 α β (1+u) (p/(1+u)) +
    minor m w 1 3*term 1 0 α β (u+v) (q/(u+v)) +
    minor m w 0 3*term 1 0 α β (1+u+v) (q/(1+u+v))=0

structure Table (m w : Label→ℝ) (u v p q a b c d e f : ℝ) : Prop extends Shape u v p q where
  mass : ∀ i,0<m i
  cof : w=weights u v p q
  law : balance m w u v p q
  a01 : lift m w 1-lift m w 0=1^4*a
  b12 : lift m w 2-lift m w 1=u^4*b
  c23 : lift m w 3-lift m w 2=v^4*c
  d02 : lift m w 2-lift m w 0=(1+u)^4*d
  e13 : lift m w 3-lift m w 1=(u+v)^4*e
  f03 : lift m w 3-lift m w 0=(1+u+v)^4*f

theorem table (h : Shape u v p q) (hm : ∀ i,0<m i)
    (hw : w=weights u v p q) (g : balance m w u v p q) :
    ∃ a b c d e f, Table m w u v p q a b c d e f := by
  have hu:=h.hu
  have hv:=h.hv
  refine ⟨(lift m w 1-lift m w 0)/1^4,
    (lift m w 2-lift m w 1)/u^4,
    (lift m w 3-lift m w 2)/v^4,
    (lift m w 2-lift m w 0)/(1+u)^4,
    (lift m w 3-lift m w 1)/(u+v)^4,
    (lift m w 3-lift m w 0)/(1+u+v)^4,
    h,hm,hw,g,?_,?_,?_,?_,?_,?_⟩
  all_goals exact (mul_div_cancel₀ _ (by positivity)).symm

namespace Table
variable (h : Table m w u v p q a b c d e f)
include h

lemma net (i : a+c=d+e) (j : a+c=f+b) : Net u v a b c d e f := by
  refine ⟨h.hu,h.hv,i,j,?_,?_,?_⟩
  · unfold L
    linear_combination h.a01+h.b12-h.d02
  · unfold R
    linear_combination h.b12+h.c23-h.e13
  · unfold K
    linear_combination h.a01+h.b12+h.c23-h.f03

lemma starts (l : Net u v a b c d e f) : a≠0 := by
  intro y
  obtain ⟨i,j⟩:=l.vanish y
  apply Shape.rigid h.toShape h.mass h.cof
  exact ⟨sub_eq_zero.mp (by rw [h.a01,y,mul_zero]),
    sub_eq_zero.mp (by rw [h.b12,i,mul_zero]),sub_eq_zero.mp (by rw [h.c23,j,mul_zero])⟩

end Table

end LinePencil
