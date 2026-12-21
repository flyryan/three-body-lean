module

public import LinePencil.Pull
public import LineMoment.Coordinates

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical
variable {u v p q : ℝ} {m w : Label → ℝ} {a b c d e f : ℝ}

open Strait LineSign LineSign.Pencil
variable {x y : Label→ℝ} {d t : ℝ}

set_option maxHeartbeats 900000 in
lemma physical (h : LineMoment.Chart x y u v p q d t) (n : ℕ) (i : Label) :
    (d*size u v)^(2+n)*moment m x (Y u v) n i=force u v n m i := by
  have hu:=h.hu
  have hv:=h.hv
  have hd:=h.hd
  obtain ⟨r01,r10⟩:=directed_pair (m:=m) (L:=size u v) (s:=d*size u v) n
    (show x 1-x 0=d*1 by linear_combination h.x1) (by positivity)
    (show Y u v 1-Y u v 0=0 by simp [Y])
    (by ring)
  obtain ⟨r02,r20⟩:=directed_pair (m:=m) (L:=u*v*(u+v)*(1+u+v)) (s:=d*size u v) n
    (show x 2-x 0=d*(1+u) by linear_combination h.x2) (by positivity)
    (show Y u v 2-Y u v 0=xp u v by simp [Y])
    (by unfold size; ring)
  obtain ⟨r03,r30⟩:=directed_pair (m:=m) (L:=u*v*(1+u)*(u+v)) (s:=d*size u v) n
    (show x 3-x 0=d*(1+u+v) by linear_combination h.x3) (by positivity)
    (show Y u v 3-Y u v 0=xq u v by simp [Y])
    (by unfold size; ring)
  obtain ⟨r12,r21⟩:=directed_pair (m:=m) (L:=v*(1+u)*(u+v)*(1+u+v)) (s:=d*size u v) n
    (show x 2-x 1=d*u by linear_combination h.x2-h.x1) (by positivity)
    (show Y u v 2-Y u v 1=xp u v by simp [Y])
    (by unfold size; ring)
  obtain ⟨r13,r31⟩:=directed_pair (m:=m) (L:=u*v*(1+u)*(1+u+v)) (s:=d*size u v) n
    (show x 3-x 1=d*(u+v) by linear_combination h.x3-h.x1) (by positivity)
    (show Y u v 3-Y u v 1=xq u v by simp [Y])
    (by unfold size; ring)
  obtain ⟨r23,r32⟩:=directed_pair (m:=m) (L:=u*(1+u)*(u+v)*(1+u+v)) (s:=d*size u v) n
    (show x 3-x 2=d*v by linear_combination h.x3-h.x2) (by positivity)
    (show Y u v 3-Y u v 2=xq u v-xp u v by simp [Y])
    (by unfold size; ring)
  rcases labels i with rfl|rfl|rfl|rfl <;>
    simp only [particle,zero_part,mul_add,mul_zero,add_zero,zero_add,r01,r10,r02,r20,r03,r30,r12,r21,r13,r31,r23,r32,
      force,useEdges,Matrix.cons_val,e01,e02,e03,e12,e13,e23,height,Read.pow,Read.mul,
      Read.sub,Read.add,size_v,Read.first,Read.second,Read.number,Nat.cast_one,Nat.cast_zero,
      pv hu,qv hu] <;> ring

def contracts (m x : Label→ℝ) (k : ℝ) :=
  ∀ i j,moment m x 0 0 i-moment m x 0 0 j=k*(x j-x i)

lemma central (h : LineMoment.Chart x y u v p q d t) {k : ℝ}
    (g : contracts m x k) (i j : Label) :
    force u v 0 m i-force u v 0 m j=(d*size u v)^2*k*(x j-x i) := by
  rw [←physical h,←physical h,←mul_sub]
  have z : moment m x (Y u v) 0=moment m x 0 0:=by simp [moment]
  rw [z,g i j,←mul_assoc]

end LinePencil
