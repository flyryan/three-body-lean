import SplitPulse

/-! The compatibility condition of the cubic equation for one pair.
The operator D here differentiates along a free line. -/
namespace Three.ZPlane
noncomputable section

structure Top (E : Type*) where
  c : E
  d : E
  t : E
  s : E
  z : E
  n : E
  g : E
  gc : E
  gd : E
  gt : E
  gs : E
  gz : E

namespace Top
variable {E : Type*} [Field E] (j : Top E)

def l (a b : E) := a+b*j.z
def m (a b : E) := b-a*j.z
def x (a b : E) := j.l a b*j.c+b*j.t
def y (a b : E) := j.m a b*j.d+a*j.s
def u (a b : E) := j.l a b*j.t
def v (a b : E) := j.m a b*j.s
def disk (a b : E) := j.u a b*j.y a b-j.v a b*j.x a b

def gap := j.n*j.g-j.t*j.gt-j.s*j.gs
def inner (a b : E) :=
  j.n*(a*j.t+j.m a b*j.c)*j.g+j.t*j.m a b*j.gz-
  j.c*j.m a b*j.t*j.gt-j.t*(2*a*j.s+j.m a b*j.d)*j.gs+2*j.y a b*j.c*j.gd
def force (a b : E) := j.x a b*j.inner a b
def shift (a b : E) :=
  j.m a b*j.t*j.gap+(j.c*j.m a b*j.s+j.t*(4*a*j.s+3*j.m a b*j.d))*j.gd
def test (a b : E) :=
  j.s*j.gd*(a*j.l a b-b*j.m a b)+j.l a b*j.m a b*j.gap
def turn (a b : E) :=
  b*j.m a b*j.s*j.gs-j.l a b*j.m a b*j.gz-a*j.l a b*j.t*j.gt

structure Free (D : E → E) : Prop where
  law : Law D
  dc : D j.c=j.t
  dd : D j.d=j.s
  dt : D j.t=0
  ds : D j.s=0
  dz : D j.z=0
  dn : D j.n=0
  dg : D j.g=0
  dgc : D j.gc=0
  dgd : D j.gd=0
  dgt : D j.gt= -j.gc
  dgs : D j.gs= -j.gd
  dgz : D j.gz=0
  flow : j.t*j.gc+j.s*j.gd=0

structure Pair (D : E → E) (a b : E) : Prop where
  free : j.Free D
  da : D a=0
  db : D b=0
  line : Line D (j.x a b) (j.u a b) (j.y a b) (j.v a b)
  equation : ∃ p∈(track line.law).ratios,
    2*(j.x a b*j.y a b)*D p-(j.u a b*j.y a b+j.v a b*j.x a b)*p=2*j.force a b

variable {j} {D : E → E} {a b : E}

lemma Free.gap_zero (f : j.Free D) : D j.gap=0 := by
  simp only [gap,f.law.sub,prodD f.law,f.dn,f.dg,f.dt,f.dgt,f.ds,f.dgs]
  linear_combination f.flow

namespace Pair
variable (h : j.Pair D a b)
include h
lemma dl : D (j.l a b)=0 := by
  simp only [l,h.free.law.add,prodD h.free.law,h.da,h.db,h.free.dz,mul_zero,zero_mul,zero_add]
lemma dm : D (j.m a b)=0 := by
  simp only [m,h.free.law.sub,prodD h.free.law,h.da,h.db,h.free.dz,mul_zero,zero_mul,zero_add,
    sub_zero]
lemma nt : j.t≠0 := right_ne_zero_of_mul h.line.nu
lemma ns : j.s≠0 := right_ne_zero_of_mul h.line.nv

set_option maxHeartbeats 800000 in
lemma first : D (j.inner a b)=j.shift a b := by
  have f := h.free
  simp only [inner,f.law.add,f.law.sub,prodD f.law,h.line.dy,two f.law,h.da,h.dm,
    f.dc,f.dd,f.dt,f.ds,f.dn,f.dg,f.dgt,f.dgs,f.dgz,f.dgd,zero_mul,mul_zero,zero_add,
    add_zero]
  unfold shift gap y v
  linear_combination j.c*j.m a b*f.flow

lemma second : D (j.shift a b)=4*j.m a b*j.s*j.t*j.gd := by
  have f := h.free
  have d3 : D 3=0 := by rw [show (3:E)=2+1 by norm_num,f.law.add,f.law.one,two f.law,zero_add]
  have d4 : D 4=0 := by rw [show (4:E)=2+2 by norm_num,f.law.add,two f.law,zero_add]
  simp only [shift,f.law.add,prodD f.law,f.gap_zero,h.dm,h.da,f.dt,f.ds,f.dc,f.dd,d3,d4,
    f.dgd,zero_mul,mul_zero,zero_add,add_zero]
  ring

lemma test_fixed : D (j.test a b)=0 := by
  have f := h.free
  simp only [test,f.law.add,f.law.sub,prodD f.law,f.gap_zero,h.dm,h.dl,h.da,h.db,f.ds,
    f.dgd,zero_mul,mul_zero,zero_add,sub_zero]

lemma raw :
    D (D (j.force a b))=2*j.u a b*j.shift a b+j.x a b*(4*j.m a b*j.s*j.t*j.gd) := by
  have d := h.free.law
  simp only [force,d.add,prodD d,h.line.dx,h.line.du,h.first,h.second]
  ring

variable [CharZero E]
set_option maxHeartbeats 800000 in
theorem obstruction : j.test a b=0 := by
  obtain ⟨p,r,eq⟩ := h.equation
  have f := h.free
  have k : D (2*j.t^3*j.test a b)=0 := by
    simp only [prodD f.law,pow_succ,pow_zero,f.law.one,f.dt,two f.law,h.test_fixed,
      zero_mul,mul_zero,zero_add]
  have z := h.line.cubic r eq f.dc f.dt f.dgd k (by
    rw [h.raw]
    unfold test shift x y u v
    ring)
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ h.nt))

end Pair
end Top
end
end Three.ZPlane
