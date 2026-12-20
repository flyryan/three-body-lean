module

public import LineGuard.Modes

@[expose] public section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

/-! Polynomial recurrence. The scalar type can be a ring or an exact arithmetic program.
All reciprocal data, including the small rational constants, are supplied as inputs. -/

inductive Col where
 | long | side | top
deriving DecidableEq

structure Seed (R : Type) where
  X : Vec R
  U : Vec R
  V : Vec R
  μ : Vec R
  cube : Pairs R
  sq : Pairs R
  a : R
  w : R
  gain : ℕ → R
  drift : ℕ → R
  slope : ℕ → ℕ → R

abbrev FieldRow (R : Type) := ℕ → Vec R
abbrev Mesh (R : Type) := ℕ → Pairs R

structure Tape (R : Type) where
  body : Col → FieldRow R
  edge : Mesh R

section Raw
variable [Zero R] [Add R] [Sub R] [Mul R]

def sum (f : ℕ → R) : ℕ → R
  | 0 => 0
  | k+1 => sum f k + f k

def plus4 (f : Label → R) := f 0 + f 1 + f 2 + f 3

def diff (Y : Vec R) (i j : Label) := Y j-Y i

def sqRow (B : FieldRow R) (i j : Label) (n : ℕ) : R :=
  sum (fun k => diff (B k) i j * diff (B (n-k)) i j) (n+1)

def metric (d : Seed R) (B : Col → FieldRow R) (i j : Label) (n : ℕ) : R :=
  sqRow (B .long) i j n + sqRow (B .side) i j n + d.w * sqRow (B .top) i j n

def updateEdge (d : Seed R) (q : Tape R) (n : ℕ) (i j : Label) :=
  if i=j then 0 else
  d.sq i j * sum (fun k=>d.slope n k * (metric d q.body i j (k+1) * q.edge (n-k) i j)) (n+1)

def pull (μ : Vec R) (E : Mesh R) (b : FieldRow R) (n : ℕ) (i : Label) :=
  plus4 fun j=> if i=j then 0 else
    μ j * sum (fun k=>E k i j * diff (b (n-k)) i j) (n+1)

def updateBody (d : Seed R) (E : Mesh R) (b : FieldRow R) (n : ℕ) (i : Label) :=
  let a:=pull d.μ E b n
  (d.a * d.gain n) * ((a i-a 0)+d.drift n*b n i)

def initial (d : Seed R) : Col → Vec R
  | .long => d.X
  | .side | .top => fun _=>0

def speed (d : Seed R) : Col → Vec R
  | .long => d.U
  | .side => d.V
  | .top => d.X

def grow {B : Type} (f : ℕ → B) (n : ℕ) (v : B) : ℕ → B :=
  fun k=>if k≤n then f k else v

def start (d : Seed R) : Tape R :=
  ⟨fun c=>grow (fun _=>initial d c) 0 (speed d c),fun _=>d.cube⟩

def advance (d : Seed R) (n : ℕ) (q : Tape R) : Tape R :=
  let E:=grow q.edge n (updateEdge d q n)
  ⟨fun c=>grow (q.body c) (n+1) (updateBody d E (q.body c) (n+1)), E⟩

def run (d : Seed R) : ℕ → Tape R
 | 0 => start d
 | n+1 => advance d n (run d n)

def triple (A B C : Vec R) :=
  let term (i j k : Label) :=
    diff A 0 i * (diff B 0 j * diff C 0 k - diff B 0 k * diff C 0 j)
  term 1 2 3 + term 2 3 1 + term 3 1 2

def measure (q : Tape R) (n : ℕ) :=
  sum (fun k=>sum (fun j=>triple (q.body .long k) (q.body .side j)
    (q.body .top (n-k-j))) (n-k+1)) (n+1)

def output (d : Seed R) (n : ℕ) := measure (run d (n-1)) n

end Raw

end LineSeries
