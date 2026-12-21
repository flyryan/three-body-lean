module

public import LineDigits.Variable

@[expose] public section
namespace LineDigits
open Polynomial

noncomputable section
open Pack
abbrev Seq := ℕ → Pack

/-- Column coefficients at order i≥1 carry the factor
4^(i-1) i! (i-1)!. A radius power carries an extra 4. -/
def pairs (i j : ℕ) := (i-1).choose (j-1) * (i-1).choose (i-j-1)

def collect (f : ℕ → Pack) : ℕ → Pack
  | 0 => lit 0
  | n+1 => collect f n + f (n+1)

def interior (i : ℕ) (f g : Seq) (c : ℕ := 4) : Pack :=
  collect (fun j=>lit (c*i*pairs i j) * f j * g (i-j)) (i-1)

def cross (i : ℕ) (f g : Seq) : Pack := f 0*g i + f i*g 0 + interior i f g

def mixed (i : ℕ) (f g : Seq) : Pack :=
  f 0*g i + lit 4*f i*g 0 + interior i f g

def inverse (i r : ℕ) (d f : Seq) : Pack :=
  -(lit (2*r)*d i + collect (fun j=>
    lit (2*(2*(i-j)+r*j)*pairs i j)*d j*f (i-j)) (i-1))

def put (f : Seq) (i : ℕ) (a : Pack) : Seq :=
  fun j=> if j=i then a else f j

def drift (i : ℕ) := if i=1 then lit 4 else -(lit (2*i*(i-1)-4))

/-- The order is b,A,D,B,L,E. The central eigenvalue is −1. -/
structure Input where
  b : Pack
  a : Pack
  d : Pack
  p : Pack
  l : Pack
  e : Pack

def target (b a e : Pack) : Input :=
  ⟨lit 66528*b,lit 66528*a,lit 97020*a,
    lit 10080*b+(lit 16800*k+lit 29442)*a+lit 15120*e,
    (lit 10416+ -(lit 6168*k))*b+
    (lit 19816*k*k + lit 20065*k + -(lit 112794*n) + -(lit 41580*w) + -(lit 17453))*a+
    (lit 8568*k+lit 15624)*e,lit 66528*e⟩

structure Tape where
  x : Seq
  z : Seq
  c : Seq
  y : Seq
  h : Seq
  u : Seq
  v : Seq
  f : Seq
  j : Seq
  d : Seq
  a : Seq
  b : Seq
  g : Seq
  m : Seq
  r : Seq
  s : Seq
  q : Seq
  p : Seq
  e : Seq
  l : Seq

/-- x,z and the W coordinates c,y,h are the unperturbed columns.
u,v and f,j are the last two coordinates of the variations. -/
def init : Tape :=
  let zero : Seq:=fun _=>lit 0
  let one:=put zero 0 (lit 1)
  let t:=put zero 1 (lit 1)
  ⟨one,t,zero,t,zero,zero,zero,zero,zero,one,one,one,
    zero,zero,zero,zero,zero,zero,zero,zero⟩

def step (v : Input) (a : Tape) (i : ℕ) : Tape :=
  let d:=put a.d i (cross i a.x a.x + w*cross i a.z a.z)
  let f:=put a.a i (inverse i 3 d a.a)
  let g:=put a.b i (inverse i 5 d a.b)
  let m:=put a.g i (-(n*a.h i))
  let h:=put a.m i (a.y i+ -(k*a.h i))
  let t:=drift i
  let l:=cross i a.x a.u + w*cross i a.z a.f
  let j:=cross i a.x a.v + w*cross i a.z a.j
  let r:=put a.r i (cross i a.c m + v.a*interior i a.y a.y 2 +
    v.p*interior i a.y a.h + v.l*interior i a.h a.h 2 + -(n*j))
  let s:=put a.s i (cross i a.c h + v.d*interior i a.y a.h +
    v.e*interior i a.h a.h 2 + l + -(k*j))
  let q:=put a.q i (mixed i r g)
  let p:=put a.p i (mixed i s g)
  let lo (u v z : Seq) := put u (i+1)
    (t*u i + -(n*mixed i v f) + -(lit 3*mixed i z q))
  let hi (u v z : Seq) := put v (i+1)
    (t*v i + mixed i u f + -(k*mixed i v f) + -(lit 3*mixed i z p))
  ⟨put a.x (i+1) (t*a.x i + -(mixed i a.x f)),
   put a.z (i+1) (t*a.z i + -(mixed i a.z f)),
   put a.c (i+1) (t*a.c i + -(mixed i a.c f) + v.b*mixed i a.h f),
   put a.y (i+1) (t*a.y i + mixed i m f),
   put a.h (i+1) (t*a.h i + mixed i h f),
   lo a.u a.v a.x,hi a.u a.v a.x,lo a.f a.j a.z,hi a.f a.j a.z,
   d,f,g,m,h,r,s,q,p,
   put a.e i (cross i a.x a.f + -(cross i a.z a.u)),
   put a.l i (cross i a.x a.j + -(cross i a.z a.v))⟩

def engine (v : Input) : ℕ → Tape
  | 0=>init
  | i+1=>step v (engine v i) (i+1)

def volume (v : Input) (i : ℕ) : Pack :=
  let q:=engine v (i-1)
  interior i q.y q.l + -(interior i q.h q.e)

end

end LineDigits
