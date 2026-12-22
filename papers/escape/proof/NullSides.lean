import NullCubic

/-! Using all three edges. Two independent edges and their sum detect a
binary quadratic without choosing a preferred frame. -/
namespace Three.ZPlane
noncomputable section
variable {E : Type*} [Field E]

def quad (p q r x y : E) := p*x^2+q*x*y+r*y^2

theorem three {a b e f p q r : E} (n : a*f-b*e≠0) (x : quad p q r a b=0)
    (y : quad p q r e f=0) (z : quad p q r (a+e) (b+f)=0) : p=0 ∧ q=0 ∧ r=0 := by
  unfold quad at x y z
  have h := pow_ne_zero 2 n
  have s : 2*p*a*e+q*(a*f+b*e)+2*r*b*f=0 := by linear_combination z-x-y
  refine ⟨(mul_eq_zero.mp (show _*p=0 from ?_)).resolve_left h,
    (mul_eq_zero.mp (show _*q=0 from ?_)).resolve_left h,
    (mul_eq_zero.mp (show _*r=0 from ?_)).resolve_left h⟩
  · linear_combination f^2*x + b^2*y - b*f*s
  · linear_combination (-2*e*f)*x+(-2*a*b)*y+(a*f+b*e)*s
  · linear_combination e^2*x + a^2*y - a*e*s

namespace Top
variable {j : Top E} {D : E → E} {a b e f : E}

structure Triple (j : Top E) (D : E → E) (a b e f : E) : Prop where
  nonzero : a*f-b*e≠0
  nz : 1+j.z^2≠0
  one : j.Pair D a b
  two : j.Pair D e f
  three : j.Pair D (a+e) (b+f)

lemma quad_test (j : Top E) (a b : E) :
    quad (j.s*j.gd-j.z*j.gap) (2*j.z*(j.s*j.gd)+(1-j.z^2)*j.gap)
      (-j.s*j.gd+j.z*j.gap) a b=j.test a b := by
  unfold test quad l m
  ring

lemma quad_turn (j : Top E) (a b : E) :
    quad (-j.t*j.gt+j.z*j.gz)
      (-j.z*(j.t*j.gt+j.s*j.gs)+(j.z^2-1)*j.gz)
      (j.s*j.gs-j.z*j.gz) a b=j.turn a b := by
  unfold turn quad l m
  ring

structure Flat (j : Top E) : Prop where
  gc : j.gc=0
  gd : j.gd=0
  gap : j.gap=0

theorem finish (h : j.Triple D a b e f) (d : j.Flat) (x : j.turn a b=0)
    (y : j.turn e f=0) (z : j.turn (a+e) (b+f)=0) : j.n*j.g=0 := by
  rw [← quad_turn] at x y z
  obtain ⟨k,u,v⟩ := ZPlane.three h.nonzero x y z
  have g : j.gz=0 := by
    apply (mul_eq_zero.mp (show (1+j.z^2)*j.gz=0 from ?_)).resolve_left h.nz
    linear_combination j.z*k-u-j.z*v
  have bnd := d.gap
  unfold gap at bnd
  linear_combination bnd-k+v+2*j.z*g

theorem flat [CharZero E] (h : j.Triple D a b e f) : j.Flat := by
  have x := h.one.obstruction
  have y := h.two.obstruction
  have z := h.three.obstruction
  rw [← quad_test] at x y z
  obtain ⟨k,u,_⟩ := ZPlane.three h.nonzero x y z
  have g : j.gap=0 := by
    apply (mul_eq_zero.mp (show (1+j.z^2)*j.gap=0 from ?_)).resolve_left h.nz
    linear_combination u-2*j.z*k
  have o : j.gd=0 := by
    apply (mul_eq_zero.mp (show j.s*j.gd=0 from ?_)).resolve_left h.one.ns
    linear_combination k+j.z*g
  have v := h.one.free.flow
  rw [o,mul_zero,add_zero] at v
  exact ⟨(mul_eq_zero.mp v).resolve_left h.one.nt,o,g⟩

namespace Pair
variable (h : j.Pair D a b)
include h
lemma wfixed (d : j.Flat) : D (j.inner a b)=0 := by
  rw [h.first]
  simp [shift,d.gd,d.gap]

lemma wlow (d : j.Flat) : D (D (j.force a b))=0 := by
  have p := h.free.law
  rw [force,prodD p,h.wfixed d,mul_zero,add_zero,prodD p,h.wfixed d,h.line.dx,h.line.du]
  ring

set_option maxHeartbeats 500000 in
lemma relation [CharZero E] (d : j.Flat) {p : E} (r : p∈(track h.line.law).ratios)
    (eq : 2*(j.x a b*j.y a b)*D p-(j.u a b*j.y a b+j.v a b*j.x a b)*p=2*j.force a b) :
    j.disk a b*(D p+2*j.t*j.gs)= -(2*j.t^2)*j.turn a b := by
  have e := h.line.affine r eq (h.wlow d)
  rw [force,prodD h.free.law,h.line.dx,h.wfixed d,mul_zero,add_zero] at e
  have k : j.disk a b*D p=2*j.u a b*j.inner a b := by
    apply mul_left_cancel₀ h.line.cross
    unfold disk
    linear_combination -e
  have s := d.gap
  unfold gap at s
  have c : j.l a b*j.inner a b= -(j.gs*j.disk a b+j.t*j.turn a b) := by
    unfold inner disk turn u v x y
    rw [d.gd]
    linear_combination j.l a b*(a*j.t+j.m a b*j.c)*s
  unfold u at k
  linear_combination k+2*j.t*c

end Pair
#print axioms finish
#print axioms flat
#print axioms Pair.relation
end Top
end
end Three.ZPlane
