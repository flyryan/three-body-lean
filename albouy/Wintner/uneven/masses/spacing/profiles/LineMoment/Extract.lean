module

public import LineMoment.Response

@[expose] public section
noncomputable section
namespace LineMoment
open Four
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}
open Beam Strait
variable {d t a b : ℝ} {w : Label→ℝ}

set_option maxHeartbeats 1000000 in
lemma Chart.extract (h : Chart X Y u v p q d t) (g : tests m X Y) :
    balance m (weights u v p q) u v p q := by
  intro α β s t'
  obtain ⟨k,l,comb⟩:=g t α β s t'
  have z:=h.annihilate comb
  have hd:=h.hd
  have hu:=h.hu
  have hv:=h.hv
  have a := directed (i:=0) (j:=1) (r:=0) (l:=1) (t:=t) hd
    (by positivity) (show X 1-X 0=d*1 by linear_combination h.x1)
    (show Y 1-Y 0=d*1*(t+0) by
      linear_combination h.y1) m (weights u v p q) α β s t'
  have b := directed (i:=1) (j:=2) (r:=(p/u)) (l:=u) (t:=t) hd
    (by positivity) (show X 2-X 1=d*u by linear_combination h.x2-h.x1)
    (show Y 2-Y 1=d*u*(t+(p/u)) by
      rw [mul_add,show d*u*(p/u)=d*p by field_simp]
      linear_combination h.y2-h.y1) m (weights u v p q) α β s t'
  have c := directed (i:=2) (j:=3) (r:=((q-p)/v)) (l:=v) (t:=t) hd
    (by positivity) (show X 3-X 2=d*v by linear_combination h.x3-h.x2)
    (show Y 3-Y 2=d*v*(t+((q-p)/v)) by
      rw [mul_add,show d*v*((q-p)/v)=d*(q-p) by field_simp]
      linear_combination h.y3-h.y2) m (weights u v p q) α β s t'
  have d' := directed (i:=0) (j:=2) (r:=(p/(1+u))) (l:=(1+u)) (t:=t) hd
    (by positivity) (show X 2-X 0=d*(1+u) by linear_combination h.x2)
    (show Y 2-Y 0=d*(1+u)*(t+(p/(1+u))) by
      rw [mul_add,show d*(1+u)*(p/(1+u))=d*p by field_simp]
      linear_combination h.y2) m (weights u v p q) α β s t'
  have e := directed (i:=1) (j:=3) (r:=(q/(u+v))) (l:=(u+v)) (t:=t) hd
    (by positivity) (show X 3-X 1=d*(u+v) by linear_combination h.x3-h.x1)
    (show Y 3-Y 1=d*(u+v)*(t+(q/(u+v))) by
      rw [mul_add,show d*(u+v)*(q/(u+v))=d*q by field_simp]
      linear_combination h.y3-h.y1) m (weights u v p q) α β s t'
  have f := directed (i:=0) (j:=3) (r:=(q/(1+u+v))) (l:=(1+u+v)) (t:=t) hd
    (by positivity) (show X 3-X 0=d*(1+u+v) by linear_combination h.x3)
    (show Y 3-Y 0=d*(1+u+v)*(t+(q/(1+u+v))) by
      rw [mul_add,show d*(1+u+v)*(q/(1+u+v))=d*q by field_simp]
      linear_combination h.y3) m (weights u v p q) α β s t'
  simp only [apply₄,scatter,self] at z
  linear_combination d^2*z - a - b - c - d' - e - f

theorem sorted (hm : ∀ i,0<m i) (s : StrictMono X) (n : notLine X Y)
    (g : tests m X Y) :
    X 3-X 2=X 1-X 0 ∧ Y 3-Y 2=Y 1-Y 0 ∧ m 0=m 3 ∧ m 1=m 2 := by
  obtain ⟨u,v,p,q,d,t,h⟩:=chart s n
  obtain ⟨rfl,rfl,k⟩:=mirror h.toShape hm (h.extract g)
  refine ⟨?_,?_,k⟩
  · linear_combination h.x3-h.x2-h.x1
  · linear_combination h.y3-h.y2-h.y1

end LineMoment
