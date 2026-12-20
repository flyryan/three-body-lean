module

public import EqualStep.Run

@[expose] public section
namespace EqualStep.Pack
open Finset

def chop (x : Field) (i : Key) := difference (x i) (x 0)
def tail (x : Jet) : Jet := fun n => x (n+1)

def wedge (s : Site) (y z : Field) (i j : Key) :=
  difference (product s (tail (chop y i)) (tail (chop z j)))
    (product s (tail (chop y j)) (tail (chop z i)))

def volume (s : Site) (q : Rows) (n : ℕ) : Wire :=
  let f:=fun i j k => product s (chop q.x i) (wedge s q.y q.z j k) n
  total (total (f 1 2 3) (f 2 3 1)) (f 3 1 2)

def vrow (s : Site) (d : Data) (n : ℕ) := volume s (run s d n) n

def expected (s : Site) (d : Data) (n : ℕ) (v : Wire) :=
  vanishes s (sub (vrow s d n) v)

end EqualStep.Pack
