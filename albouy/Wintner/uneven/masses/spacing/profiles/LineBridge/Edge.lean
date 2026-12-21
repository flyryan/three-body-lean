module

public import LineBridge.Forces

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open Strait Beam
def endVec : Label→ℝ := ![0,0,0,1]
def delta (m x y : Label→ℝ) (b : ℕ) (i j : Label) :=
  piece m x y b i j*rel x endVec i j

variable {x y m : Label→ℝ} {i : Label}
lemma delta_zero {j : Label} (b : ℕ) (d : endVec j=endVec i) :
    delta m x y b i j=0 := by simp [delta,rel,d]

lemma on_end (b : ℕ) {s g l p : ℝ} (d : endVec i=0) (a : x 3-x i=g) (hg : 0<g)
    (c : y 3-y i=p) (h : g*l=s) :
    s^(3+b)*delta m x y b i 3=m 3*(l*(l^2*(l*p)^b)) ∧
    s^(3+b)*delta m x y b 3 i= -(m i*(l*(l^2*(l*p)^b))) := by
  obtain ⟨u,v⟩:=directed_pair (m:=m) b a hg c h
  have r : s*rel x endVec i 3=l:=by
    rw [rel,d,a,show endVec 3=1 from rfl,sub_zero,←h];field_simp
  have t : rel x endVec 3 i=rel x endVec i 3:=by
    rw [rel,rel,←neg_sub (endVec i),←neg_sub (x i),neg_div_neg_eq]
  simp only [delta,t,show 3+b=(2+b)+1 by omega,pow_succ]
  constructor
  · linear_combination s*rel x endVec i 3*u+m 3*(l^2*(l*p)^b)*r
  · linear_combination s*rel x endVec i 3*v-m i*(l^2*(l*p)^b)*r

def rawZ (U V : ℝ) (b : ℕ) (i : Label) :=
  ∑ j,delta (ray U V) (X U V) (Y U V) b i j

open LineSign.Pencil
set_option maxHeartbeats 800000 in
lemma wall_eq (h : Site U V) (b : ℕ) (i : Label) :
    size U V^(3+b)*rawZ U V b i=tab U V (wall b) i := by
  have hu:=h.left
  have hv:=h.pos
  obtain ⟨a,a'⟩:=on_end (m:=ray U V) (i:=0) (s:=size U V) (l:=base U V) b rfl
    (show X U V 3-X U V 0=1+U+V by simp [X]) (by positivity)
    (show Y U V 3-Y U V 0=xq U V by simp [Y])
    (by unfold size base; ring)
  obtain ⟨c,c'⟩:=on_end (m:=ray U V) (i:=1) (s:=size U V) (l:=U*V*(1+U)*(1+U+V)) b rfl
    (show X U V 3-X U V 1=U+V by simp [X];ring) (by positivity)
    (show Y U V 3-Y U V 1=xq U V by simp [Y])
    (by unfold size;ring)
  obtain ⟨d,d'⟩:=on_end (m:=ray U V) (i:=2) (s:=size U V) (l:=U*(1+U)*(U+V)*(1+U+V)) b rfl
    (show X U V 3-X U V 2=V by simp [X]) (by positivity)
    (show Y U V 3-Y U V 2=xq U V-xp U V by simp [Y])
    (by unfold size;ring)
  have small (i j : Label) (hi : endVec i=0) (hj : endVec j=0) :
      delta (ray U V) (X U V) (Y U V) b i j=0:=delta_zero _ (hj.trans hi.symm)
  have s₀ : endVec 0=0:=rfl
  have s₁ : endVec 1=0:=rfl
  have s₂ : endVec 2=0:=rfl
  have s₃ : delta (ray U V) (X U V) (Y U V) b 3 3=0:=delta_zero _ rfl
  unfold rawZ
  rw [show ∀ f : Label→ℝ,∑ j,f j=f 0+f 1+f 2+f 3 from fun f=>Fin.sum_univ_four f]
  rcases labels i with rfl|rfl|rfl|rfl <;>
    simp only [small 0 0 s₀ s₀,small 0 1 s₀ s₁,small 0 2 s₀ s₂,
      small 1 0 s₁ s₀,small 1 1 s₁ s₁,small 1 2 s₁ s₂,
      small 2 0 s₂ s₀,small 2 1 s₂ s₁,small 2 2 s₂ s₂,s₃,zero_add,add_zero,mul_add,a,c,d,a',c',d',
      tab,wall,Matrix.cons_val,Read.mul,Read.neg,Read.add,Read.pow,Read.number,Read.first,
      Read.second,Nat.cast_one,e03,e13,e23,height,Read.sub,pv hu,qv hu] <;>
    simp only [base,ray,tab,Matrix.cons_val] <;> ring

end LineBridge
