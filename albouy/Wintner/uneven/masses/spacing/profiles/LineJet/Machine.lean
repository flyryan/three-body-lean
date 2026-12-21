module

public import LineJet.Project

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

/-! Work in a basis in the label space modulo common translations.
The variables on each edge are the two slopes relative to the first
basis vector. In particular their primes are reserved for `projected`. -/

inductive Slot where
  | first | second | third
  deriving DecidableEq

abbrev Row (R : Type) := Slot→R
def triple {R : Type} (x y z : R) : Row R
  | .first => x
  | .second => y
  | .third => z

def volume {R : Type} [Mul R] [Sub R] [Add R] (x y z : Row R) :=
  let e (i j k : Slot) := x i*(y j*z k-y k*z j)
  e .first .second .third+e .second .third .first+e .third .first .second

def combine (q : ℕ→Expr) : ℕ→Expr
  | 0 => 0
  | n+1 => combine q n+q n

structure Plan where
  a : Expr
  pitch : Expr
  slope : Expr
  wide : Expr
  high : Expr
  rate : Expr
  map : ℕ→Row Expr

abbrev Blocks := Slot→ℕ→Row Expr

structure Tape where
  block : Blocks
  link : ℕ→Expr
  ok : Bool

open Expr

def beginAt : Slot→Row Expr
  | .first => triple 1 0 0
  | _ => triple 0 0 0

def velocity (p : Plan) : Slot→Row Expr
  | .first => triple 0 p.slope 0
  | .second => triple p.pitch 1 0
  | .third => triple 1 0 0

def start (p : Plan) : Tape :=
  ⟨fun c k=>if k=0 then beginAt c else velocity p c,fun _=>1,true⟩

def line (R : Row Expr) := R .first+atom 2*R .second+atom 3*R .third

def square (q : ℕ→Row Expr) (n : ℕ) :=
  combine (fun j => line (q j) * line (q (n-j))) (n+1)

def radius (p : Plan) (q : Blocks) (n : ℕ) :=
  square (q .first) n+p.wide*square (q .second) n+p.high*square (q .third) n

def weight (n k : ℕ) :=
  rat (-((3*(k+1)+2*(n-k):ℕ):ℤ)) (2*(n+1))

def inv (p : Plan) (q : Tape) (n : ℕ) :=
  combine (fun k=>weight n k*(radius p q.block (k+1)*q.link (n-k))) (n+1)

def pushAt {α : Type} (q : ℕ→α) (n : ℕ) (x : α) (k : ℕ) := if k≤n then q k else x

def links (p : Plan) (q : Tape) (n : ℕ) := pushAt q.link n (inv p q n)

def raw (q : Blocks) (E : ℕ→Expr) (n : ℕ) (c : Slot) :=
  combine (fun k=>E k*line (q c (n-k))) (n+1)

def drift (n : ℕ) := rat (2-((n*(n-1):ℕ):ℤ)) 2

def gain (n : ℕ) := rat 1 (n*(n+1))

def update (p : Plan) (q : Blocks) (v : Expr) (n : ℕ) (c i : Slot) :=
  (gain n*p.a)*(projected (fun k=>p.map k i) v + drift n * p.rate * q c n i)

def legal (d : Slot→Expr) := covers (d .first) && covers (d .second) && covers (d .third)

def advance (p : Plan) (q : Tape) (n : ℕ) : Tape :=
  let J:=links p q n
  let v:=raw q.block J (n+1)
  ⟨fun c=>pushAt (q.block c) (n+1) (update p q.block (v c) (n+1) c),J,q.ok && legal v⟩

def run (p : Plan) : ℕ→Tape
  | 0 => start p
  | n+1 => advance p (run p n) n

/-- One last normal coefficient needs no new inverse-cube term.
The first two columns at this last order cannot change the volume. -/
def endPull (q : Tape) (n : ℕ) :=
  combine (fun k=>q.link k*line (q.block .third (n+1-k))) (n+1)

def finish (p : Plan) (q : Tape) (n : ℕ) : Tape :=
  let v:=endPull q n
  ⟨fun c=>pushAt (q.block c) (n+1)
    (if c=.third then update p q.block v (n+1) .third else triple 0 0 0),
    q.link,q.ok && covers v⟩

def measure (q : Blocks) (n : ℕ) :=
  combine (fun i=>combine (fun j=>
    volume (q .first i) (q .second j) (q .third (n-i-j))) (n-i+1)) (n+1)

def target (p : Plan) (n : ℕ) := finish p (run p n) n
def row (p : Plan) (n : ℕ) := measure (target p n).block (n+3)

end LineJet
