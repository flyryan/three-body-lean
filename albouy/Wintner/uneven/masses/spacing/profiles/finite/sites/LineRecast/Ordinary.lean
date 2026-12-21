module

public import LineRecast.Transport

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


/-- Columns before the change to the basis X,Y,MY. -/
structure Start (R : Type) where
  rate : R
  raw : Table R

namespace Start

variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R]

variable (s : Start R)

def U := s.raw 1 0 .first
def V := s.raw 1 0 .second
def P := s.raw 1 0 .third
def K := s.raw 2 0 .third

def pivot (C : ℤ→R) := C 24*(s.raw 0 1 .third-s.rate) - C 94*s.V
def numerator (C : ℤ→R) := C 35*s.raw 2 0 .second - C 24*(s.U+s.raw 1 1 .third)
def sixth (C : ℤ→R) := C 2*s.P*s.numerator C+s.K*s.pivot C

def bench (unit p d q : R) (high : ℕ→R) : Bench R :=
  ⟨unit,s.rate,s.raw,p,d,q,high⟩

/-- Take d=P and twice the pitch equal to minus K. In the residue field
the formula remains well-defined even when P vanishes. -/
def ordinary (unit half : R) : Bench R :=
  s.bench unit (0-s.K*half) s.P unit
    (fun i=>repeatMul unit s.P (i-2)*s.raw i 0 .third)

def check (C : ℤ→R) (half : R) : Prop :=
  s.sixth C=0 ∧ Rules C (s.ordinary (C 1) half)

end Start

open LineSeries
variable {R S : Type}
variable [Zero R] [Add R] [Sub R] [Mul R] [Zero S] [Add S] [Sub S] [Mul S]


structure Moves (f : Link R S) (x : Start R) (y : Start S) : Prop where
  rate : f.ok x.rate y.rate
  raw : ∀ i j c, f.ok (x.raw i j c) (y.raw i j c)

namespace Moves

variable {f : Link R S} {x : Start R} {y : Start S}
variable {C : ℤ→R} {D : ℤ→S} (w : Moves f x y) (c : ∀ z,f.ok (C z) (D z))

include w c
lemma sixth : f.ok (x.sixth C) (y.sixth D) := by
  have a:=f.minus (f.times (c 24) (f.minus (w.raw 0 1 .third) w.rate))
    (f.times (c 94) (w.raw 1 0 .second))
  have n:=f.minus (f.times (c 35) (w.raw 2 0 .second))
    (f.times (c 24) (f.plus (w.raw 1 0 .first) (w.raw 1 1 .third)))
  exact f.plus (f.times (f.times (c 2) (w.raw 1 0 .third)) n)
    (f.times (w.raw 2 0 .third) a)

lemma ordinary {r : R} {s : S} (h : f.ok r s) :
    Along f (x.ordinary (C 1) r) (y.ordinary (D 1) s) := by
  have k:=w.raw 1 0 .third
  exact ⟨c 1,w.rate,w.raw,f.minus f.zero (f.times (w.raw 2 0 .third) h),k,c 1,
    fun i _=>f.times (lift_pow f (c 1) k (i-2)) (w.raw i 0 .third)⟩

end Moves

end

end LineRecast
