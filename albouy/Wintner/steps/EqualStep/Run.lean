module

public import EqualStep.Arith

@[expose] public section
namespace EqualStep.Pack
open Finset

/-! Formal coefficient program. Each entry is an integer expression in the
seven supplied wires. The input witnesses need not be independent variables. -/

abbrev Key := Fin 4
def width (j i : Key) := ((j.val:ℤ)-i.val).natAbs

abbrev Jet := ℕ→Wire
abbrev Field := Key→Jet
abbrev Links := Key→Key→Jet

structure Data where
  right : Wire
  mass : Wire
  shear : Wire
  delta : Wire
  tip : Wire
  pitch : Wire
  norm : Wire

structure Rows where
  x : Field
  y : Field
  z : Field

def difference (a b : Jet) : Jet := fun n => sub (a n) (b n)

def product (s : Site) (a b : Jet) : Jet :=
  fun n => combine s (fun k => times s (a k) (b (n-k))) (n+1)

def square (s : Site) (x : Field) (i j : Key) : Jet :=
  let d:=difference (x j) (x i)
  product s d d

def metricRow (s : Site) (d : Data) (q : Rows) (i j : Key) : Jet :=
  fun n => mulQ s 1 (width j i ^ 2)
    (total (total (square s q.x i j n) (square s q.y i j n))
      (times s d.norm (square s q.z i j n)))

def advance (a : Jet) (n : ℕ) (b : Wire) : Jet := fun i => if i≤n then a i else b

def reciprocal (s : Site) (d : Jet) : ℕ→Jet
  | 0 => fun _ => constant s 1
  | n+1 =>
    let a:=reciprocal s d n
    advance a n (combine s (fun k => mulQ s (-(3*((k:ℤ)+1)+2*↑(n-k:ℕ))) (2*(n+1))
      (times s (d (k+1)) (a (n-k)))) (n+1))

def links (s : Site) (d : Data) (q : Rows) (n : ℕ) : Links :=
  fun i j k => mulQ s 1 (width j i ^ 3)
    (reciprocal s (metricRow s d q i j) n k)

def four (a b c d : Wire) (i : Key) : Wire :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def massAt (s : Site) (d : Data) (j : Key) : Wire :=
  let a:=scale s 63 d.mass
  let b:=scale s 22 d.mass
  let y:=scale s 63 d.right
  four a (total b y) (total a (scale s 22 d.right)) y j

def gravity (s : Site) (d : Data) :=
  mulQ s 151 8 (total d.mass d.right)

def over (f : Key→Wire) := total (total (f 0) (f 1)) (total (f 2) (f 3))

def fieldAt (s : Site) (d : Data) (h : Links) (x : Field) (n : ℕ) (i : Key) : Wire :=
  over fun j => if i=j then constant s 0 else
    times s (massAt s d j) (product s (h i j) (difference (x j) (x i)) n)

def update (s : Site) (d : Data) (h : Links) (n : ℕ) (x : Field) : Field :=
  let a:=fieldAt s d h x n
  let g:=scale s (2-((n:ℤ)-1)*n) (gravity s d)
  fun i => advance (x i) n (mulQ s 1 (n*(n+1))
    (total (sub (a i) (a 0)) (times s g (x i n))))

def initial (s : Site) (d : Data) : Rows :=
  let o:=constant s 0
  let a:=four o o d.delta d.tip
  let j:=fun i : Key => constant s i.val
  ⟨fun i => advance (fun _ => j i) 0 (times s d.shear (a i)),
   fun i => advance (fun _ => o) 0 (total (times s d.pitch (j i)) (a i)),
   fun i => advance (fun _ => o) 0 (j i)⟩

def run (s : Site) (d : Data) : ℕ→Rows
  | 0 => initial s d
  | n+1 =>
    let q:=run s d n
    let g:=update s d (links s d q (n+1)) (n+1)
    ⟨g q.x,g q.y,g q.z⟩

end EqualStep.Pack
