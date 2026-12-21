module

public import LineBox.Compute

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

/-- In the recurrence use a shifted integer center so the kernel can evaluate
the arithmetic in naturals. A zero first coordinate signals loss of the bound. -/
structure Slim where
  v : ℕ
  r : ℕ

namespace Slim

def M : ℕ := 2^512
def den : ℕ := 2^256
def guard (p : Slim) := 1-(1-p.v)
def gap (p : Slim) := (p.v-M)+(M-p.v)
def push (p : Ball) : Slim :=
  ⟨if p.ok then ((M:ℤ)+p.c).toNat else 0,p.r.toNat⟩
def pull (p : Slim) : Ball := ⟨(p.v:ℤ)-M,p.r,decide (0<p.v)⟩

instance : Zero Slim := ⟨⟨M,0⟩⟩
instance : Add Slim :=
  ⟨fun p q=>⟨(p.v+q.v-M)*(guard p*guard q),p.r+q.r⟩⟩
instance : Sub Slim :=
  ⟨fun p q=>⟨(M+p.v-q.v)*(guard p*guard q),p.r+q.r⟩⟩

def raw (p q : Slim) : Slim :=
  ⟨((p.v*q.v+M*(M+den)-M*(p.v+q.v))/den)*(guard p*guard q),
   (gap p*q.r+gap q*p.r+p.r*q.r)/den+2⟩
instance : Mul Slim := ⟨raw⟩

def launch (d : Seed Ball) : Seed Slim where
  X i:=push (d.X i)
  U i:=push (d.U i)
  V i:=push (d.V i)
  μ i:=push (d.μ i)
  cube i j:=push (d.cube i j)
  sq i j:=push (d.sq i j)
  a:=push d.a
  w:=push d.w
  gain n:=push (d.gain n)
  drift n:=push (d.drift n)
  slope n k:=push (d.slope n k)

end Slim

def compact (μ X : Vec Ball) (l b t r : Ball) : Table Ball := fun n k a u z=>
  Slim.pull (output (Slim.launch (program μ X l b t r a u z)) n) /
    (if k=1 then a else square a)

end LineBox
