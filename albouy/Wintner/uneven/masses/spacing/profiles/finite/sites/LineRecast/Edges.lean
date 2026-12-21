module

public import LineRecast.Ordinary

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open Four (Label)
variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R]


/-- Four ordered sites (0,2,u,v). The last two entries of the two
test columns are (d,t) and (e,g) with dg−te=1. The inverse gaps
are signed, with a zero specified on the diagonal. -/
structure Diagram (R : Type) where
  unit : R
  half : R
  u : R
  v : R
  gap : Label → Label → R
  mass : Label → R
  d : R
  t : R
  e : R
  g : R

namespace Diagram

variable (b : Diagram R)

def lead (F : Label→R) := (F 1-F 0)*b.half
def mid (F : Label→R) := F 2-F 0-b.u*b.lead F
def far (F : Label→R) := F 3-F 0-b.v*b.lead F
def project (F : Label→R) : Row R :=
  triple (b.lead F) (b.g*b.mid F - b.e*b.far F) (b.d*b.far F - b.t*b.mid F)

def rel (a c : R) (i j : Label) :=
  let x:=![0,0,a,c]
  (x j-x i)*b.gap i j

def edge (r s : ℕ) (i j : Label) :=
  let x:=b.gap i j
  let y:=b.mass j*(x*x)
  (if i<j then y else 0-y) * (repeatMul b.unit (b.rel b.d b.t i j) r *
    repeatMul b.unit (b.rel b.e b.g i j) s)

def net (r s : ℕ) (i : Label) :=
  b.edge r s i 0+b.edge r s i 1+b.edge r s i 2+b.edge r s i 3

def start (l : R) : Start R where
  rate:=l
  raw i j:=b.project (b.net i j)

end Diagram

/-! Reduction at the four sites. A unit pivot at the skew-symmetric
inverse gives the two columns of the central mass pencil. -/
def incident (C : ℤ→R) (flip : Bool) (t h l : R) : Diagram R where
  unit:=C 1
  half:=C 34
  u:=C 3
  v:=C 6
  gap i j:=C (!![0,34,45,56;33,0,1,17;22,66,0,45;11,50,22,0] i j)
  mass i:= C (![55,4,42,33] i)*h+C (![38,55,1,37] i)*l
  d:=if flip then t else C 1
  t:=if flip then C 1 else t
  e:=if flip then C (-1) else 0
  g:=if flip then 0 else C 1

def tip (C : ℤ→R) (flip : Bool) (t h l : R) :=
  (incident C flip t h l).start l

end

end LineRecast
