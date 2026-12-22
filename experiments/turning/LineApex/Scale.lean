module

public import LineApex.Equation

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


/-! Eliminate the two squared scales homogeneously. Either diagonal
coefficient may vanish, even when both inhomogeneous terms also vanish. -/

structure Clock (R : Type) where
  B : R
  H : R
  a : R
  b : R
  D : R

structure Quadratic (R : Type) where
  c : R
  d : R
  e : R

structure Mixed (R : Type) extends Quadratic R where
  g : R
  h : R

variable {R : Type} [CommRing R]

def Clock.V (c : Clock R) := c.H*c.a-c.b*c.B
def Clock.first (c : Clock R) (x y : R) := c.B*x+c.H*y
def Clock.second (c : Clock R) (x y z : R) := c.a*x+c.b*y+c.D*z

def Quadratic.eval (q : Quadratic R) (x y : R) := q.c*x^2+q.d*y*x+q.e*y^2

def Mixed.form (q : Mixed R) (x y z : R) :=
  q.eval x y + (q.g*x+q.h*y)*z

def Mixed.project (q : Mixed R) (c : Clock R) : Quadratic R :=
  ⟨c.D*q.c-q.g*c.a,c.D*q.d-q.g*c.b-q.h*c.a,c.D*q.e-q.h*c.b⟩

lemma Mixed.project_eval (q : Mixed R) (c : Clock R) (x y z : R)
    (s : c.second x y z=0) (v : q.form x y z=0) :
    (q.project c).eval x y=0 := by
  simp only [project,Quadratic.eval]
  unfold Clock.second at s
  unfold form Quadratic.eval at v
  linear_combination c.D*v-(q.g*x+q.h*y)*s

def Quadratic.resultant (f g : Quadratic R) :=
  (f.c*g.e-f.e*g.c)^2-(f.c*g.d-f.d*g.c)*(f.d*g.e-f.e*g.d)

/-- A common root need not keep either quadratic of full degree. -/
lemma Quadratic.kill (f g : Quadratic R) (x y : R)
    (u : f.eval x y=0) (v : g.eval x y=0) :
    f.resultant g*x^3=0 := by
  unfold eval at u v
  have p : (f.c*g.e-f.e*g.c)*x^2= -(f.d*g.e-f.e*g.d)*x*y := by
    linear_combination g.e*u-f.e*v
  have q : (f.c*g.d-f.d*g.c)*x^2=(f.d*g.e-f.e*g.d)*y^2 := by
    linear_combination g.d*u-f.d*v
  unfold resultant
  linear_combination (f.c*g.e-f.e*g.c)*x*p-(f.d*g.e-f.e*g.d)*x*q-(f.d*g.e-f.e*g.d)*y*p

def Mixed.short (f : Mixed R) (c : Clock R) := (f.project c).eval c.H (-c.B)

def Mixed.det (f g : Mixed R) (c : Clock R) :=
  (g.g*c.H-g.h*c.B)*f.eval c.H (-c.B) - (f.g*c.H-f.h*c.B)*g.eval c.H (-c.B)

def Mixed.critical (f g : Mixed R) (c : Clock R) := (f.project c).resultant (g.project c)

def Cubic.subst (f : Cubic R) (a r w d : R) :=
  f.c00 * r^0 * a^3 * w^0 * d^2 +
  f.c01 * r^0 * a^2 * w^1 * d^1 +
  f.c02 * r^0 * a^1 * w^2 * d^0 +
  f.c10 * r^1 * a^2 * w^0 * d^2 +
  f.c11 * r^1 * a^1 * w^1 * d^1 +
  f.c12 * r^1 * a^0 * w^2 * d^0 +
  f.c20 * r^2 * a^1 * w^0 * d^2 +
  f.c21 * r^2 * a^0 * w^1 * d^1 +
  f.c30 * r^3 * a^0 * w^0 * d^2
def Cubic.last (f : Cubic R) (c : Clock R) := f.subst c.H (-c.B) (-c.V) c.D

end

end LineApex
