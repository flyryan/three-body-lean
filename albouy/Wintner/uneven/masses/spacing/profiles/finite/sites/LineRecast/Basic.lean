module

public import LineRibbon.Conclusion
public import LinePack.Compute

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


/-! Change coordinates in the space of four labels modulo constants.
The same formulas are used before and after reduction. We use no
field operations in the coordinate changes below. -/

def repeatMul {R : Type} [Mul R] (unit a : R) : ℕ → R
  | 0 => unit
  | n+1 => repeatMul unit a n*a

/-- Input moments are in the basis X,T,W, with the table indexed by
the exponents of the two slopes. The field named 'third' supplies
only the possibly singular pure moments, starting at order three. -/
structure Bench (R : Type) where
  one : R
  rate : R
  raw : Table R
  pitch : R
  span : R
  gain : R
  third : ℕ→R

namespace Bench

variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R]

variable (b : Bench R)

def U := b.raw 1 0 .first
def V := b.raw 1 0 .second
def P := b.raw 1 0 .third
def K := b.raw 2 0 .third

def alpha := b.span*b.U - b.rate*b.pitch

/-- Coordinates of moments in the intermediate basis X,dT,dPW.
The third coordinate at (2,0) comes from order five. -/
def axis (i j : ℕ) : Row R :=
  let n:=i+j
  let w:=if 3≤n then b.gain else b.one
  let a:=repeatMul b.one b.span (n-1)
  let h:=a*repeatMul b.one b.P j*w
  if n=0 then triple (0-b.rate) 0 0
  else triple (b.raw i j .first * b.span * h) (b.raw i j .second * h)
    (if j=0 then
        if i=1 then b.one else
        if i=2 then 0-(b.pitch+b.pitch) else b.third i
     else b.raw i j .third*a*repeatMul b.one b.P (j-1)*w)

/-- Substitute the two affine forms into the monomial, using the same
extra factor for every summand of a high moment. The counters r,s
track the powers already incorporated in the intermediate basis. -/
def depth (n i j : ℕ) (c : Slot) :=
  (if 3≤n ∧ i+j<3 then b.gain else b.one)*b.axis i j c

def inner (n : ℕ) (c : Slot) : ℕ→ℕ→ℕ→R
  | 0, r, s => b.depth n r s c
  | j+1,r,s => b.alpha*inner n c j r s + b.V*inner n c j (r+1) s + inner n c j r (s+1)

def outer (n j : ℕ) (c : Slot) : ℕ→ℕ→R
  | 0, r => b.inner n c j r 0
  | i+1,r => b.pitch*outer n j c i r + outer n j c i (r+1)

def change (r : Row R) : Row R :=
  let y:=r .second - b.V*r .third
  triple (r .first-b.pitch*y-b.alpha*r .third) y (r .third)

def output : Table R :=
  fun i j=>b.change (fun c=>b.outer (i+j) j c i 0)

def value := fetch b.rate b.output

end Bench

end

end LineRecast
