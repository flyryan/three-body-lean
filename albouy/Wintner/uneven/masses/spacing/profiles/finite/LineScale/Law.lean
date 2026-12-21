module

public import LineScale.Inverse
public import LineDigits.Six

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


/-- In the basis X,Y,Z with Z=M Y, the operator satisfies
M X=−X and M Z=b X−n Y−k Z. The last two coordinates of
H(Y,Y), H(Y,Z), H(Z,Z) are (a,0), (p,d), (l,e). -/
structure Params (R : Type) where
  k : R
  n : R
  w : R
  b : R
  a : R
  d : R
  p : R
  l : R
  e : R

/-- Column series in the zero-shear first variation.
x,z are radial columns on the axis and c,y,h the components of
the transverse column. u,v and f,j are the projected responses. -/
structure State (R : Type) where
  x : Series R
  z : Series R
  c : Series R
  y : Series R
  h : Series R
  u : Series R
  v : Series R
  f : Series R
  j : Series R
  rad3 : Series R
  rad5 : Series R

namespace State
variable (a : State R) (p : Params R)

def rad (i : ℕ) := cv a.x a.x i + p.w*cv a.z a.z i
def my (i : ℕ) := -p.n * a.h i
def mh (i : ℕ) := a.y i - p.k*a.h i
def first (i : ℕ) := cv a.x a.u i + p.w*cv a.z a.f i
def second (i : ℕ) := cv a.x a.v i + p.w*cv a.z a.j i
def r (i : ℕ) := cv a.c (a.my p) i + p.a*(cv a.y a.y i/2) +
  p.p*cv a.y a.h i + p.l*(cv a.h a.h i/2) - p.n*a.second p i
def s (i : ℕ) := cv a.c (a.mh p) i + p.d*cv a.y a.h i +
  p.e*(cv a.h a.h i/2) + a.first p i - p.k*a.second p i
def qr := cv (a.r p) a.rad5
def qs := cv (a.s p) a.rad5

def lo (i : ℕ) := cv a.x a.f i - cv a.z a.u i
def hi (i : ℕ) := cv a.x a.j i - cv a.z a.v i
def vol (i : ℕ) := cv a.y a.hi i - cv a.h a.lo i

def loadx (i : ℕ) := -cv a.x a.rad3 i
def loadz (i : ℕ) := -cv a.z a.rad3 i
def loadc (i : ℕ) := -cv a.c a.rad3 i + p.b*cv a.h a.rad3 i
def loady (i : ℕ) := cv (a.my p) a.rad3 i
def loadh (i : ℕ) := cv (a.mh p) a.rad3 i
def loadu (i : ℕ) := -p.n*cv a.v a.rad3 i - 3*cv a.x (a.qr p) i
def loadv (i : ℕ) := cv a.u a.rad3 i - p.k*cv a.v a.rad3 i - 3*cv a.x (a.qs p) i
def loadf (i : ℕ) := -p.n*cv a.j a.rad3 i - 3*cv a.z (a.qr p) i
def loadj (i : ℕ) := cv a.f a.rad3 i - p.k*cv a.j a.rad3 i - 3*cv a.z (a.qs p) i
end State

structure Origin (a : State R) : Prop where
  x : a.x 0=1 ∧ a.x 1=0
  z : a.z 0=0 ∧ a.z 1=1
  c : a.c 0=0 ∧ a.c 1=0
  y : a.y 0=0 ∧ a.y 1=1
  h : a.h 0=0 ∧ a.h 1=0
  u : a.u 0=0 ∧ a.u 1=0
  v : a.v 0=0 ∧ a.v 1=0
  f : a.f 0=0 ∧ a.f 1=0
  j : a.j 0=0 ∧ a.j 1=0
  rad3 : a.rad3 0=1
  rad5 : a.rad5 0=1

/-- Coefficient form of the differential equations after differentiation
in the squared transverse scale, at zero. -/
structure Law (p : Params R) (a : State R) : Prop extends Origin a where
  inv3 (i : ℕ) : 0 < i → a.rad3 i=invStep 3 (a.rad p) a.rad3 i
  inv5 (i : ℕ) : 0 < i → a.rad5 i=invStep 5 (a.rad p) a.rad5 i
  pushx (i : ℕ) : 0 < i → a.x (i+1)=kick a.x a.loadx i
  pushz (i : ℕ) : 0 < i → a.z (i+1)=kick a.z a.loadz i
  pushc (i : ℕ) : 0 < i → a.c (i+1)=kick a.c (a.loadc p) i
  pushy (i : ℕ) : 0 < i → a.y (i+1)=kick a.y (a.loady p) i
  pushh (i : ℕ) : 0 < i → a.h (i+1)=kick a.h (a.loadh p) i
  pushu (i : ℕ) : 0 < i → a.u (i+1)=kick a.u (a.loadu p) i
  pushv (i : ℕ) : 0 < i → a.v (i+1)=kick a.v (a.loadv p) i
  pushf (i : ℕ) : 0 < i → a.f (i+1)=kick a.f (a.loadf p) i
  pushj (i : ℕ) : 0 < i → a.j (i+1)=kick a.j (a.loadj p) i

end

end LineScale
