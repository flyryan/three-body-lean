module

public import LineBox.Band

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

/- Break a large reduction at scalar equalities. An incorrect stored number
is rejected before it can be used to justify an exclusion. -/
def same (x y : Ball) := x.ok && y.ok && x.c == y.c && x.r == y.r

lemma same_eq {x y : Ball} (e : same x y=true) : x=y := by
  cases x
  cases y
  simp only [same,Bool.and_eq_true,beq_iff_eq] at e
  rw [e.1.1.1,e.1.1.2,e.1.2,e.2]

structure Packet where
  p : Ball
  s : Ball
  samples : Fin 5 → Ball × Ball

namespace Packet
def item (v : Packet) (a : Ball) : Ball × Ball :=
  if a.c=unit then v.samples 0 else
  if a.c=unit*2 then v.samples 1 else if a.c=unit*3 then v.samples 2 else
  if a.c=unit*4 then v.samples 3 else v.samples 4

def left (v : Packet) (a : Ball) := (v.item a).1
def right (v : Packet) (a : Ball) := (v.item a).2

def base (v : Packet) :=
  away v.p && away v.s && away (eliminate count v.left v.right)

def reads (v : Packet) (f g : Ball → Ball) (n : ℕ) :=
  let a:=count n
  (if n=5 then true else same (f a) (v.left a)) && same (g a) (v.right a)

def pitch (v : Packet) (t : Table Ball) (h : Bool) (a : Ball) :=
  if h then (0 - t 6 1 a 0 0)/v.p else 0

def speed (v : Packet) (t : Table Ball) (h : Bool) (a : Ball) :=
  (0 - (if h then t 7 1 else t 8 2) a (v.pitch t h a) 0) / v.s

def f (v : Packet) (t : Table Ball) (h : Bool) (a : Ball) :=
  if h then t 8 1 a (v.pitch t h a) (v.speed t h a)
  else a*t 7 1 a 0 (v.speed t h a)

def g (v : Packet) (t : Table Ball) (h : Bool) (a : Ball) :=
  t 9 1 a (v.pitch t h a) (v.speed t h a)

def stage (v : Packet) (t : Table Ball) (h : Bool) :=
  v.base && same (if h then pivot t else 1) v.p &&
    same (if h then sweep t 7 1 (v.pitch t h) else sweep t 8 2 (fun _=>0)) v.s

def sample (v : Packet) (t : Table Ball) (h : Bool) :=
  v.reads (v.f t h) (v.g t h)

lemma final {v : Packet} {f g : Ball→Ball} (a : v.base=true)
    (h1 : v.reads f g 1=true) (h2 : v.reads f g 2=true) (h3 : v.reads f g 3=true)
    (h4 : v.reads f g 4=true) (h5 : v.reads f g 5=true) :
    away (eliminate count f g)=true := by
  have aux {n : ℕ} (k : n≠5) (h : v.reads f g n=true) :
      f (count n)=v.left (count n) ∧ g (count n)=v.right (count n) := by
    simp only [reads,ite_eq_right k,Bool.and_eq_true] at h
    exact ⟨same_eq h.1,same_eq h.2⟩
  obtain ⟨f1,g1⟩:=aux (by decide) h1
  obtain ⟨f2,g2⟩:=aux (by decide) h2
  obtain ⟨f3,g3⟩:=aux (by decide) h3
  obtain ⟨f4,g4⟩:=aux (by decide) h4
  have g5 : g (count 5)=v.right (count 5) := by
    simp only [reads,ite_true,Bool.true_and] at h5
    exact same_eq h5
  have x : readCub count f=readCub count v.left := by
    simp only [readCub,f1,f2,f3,f4]
  have y : readQuart count g=readQuart count v.right := by
    simp only [readQuart,g1,g2,g3,g4,g5]
  unfold eliminate
  rw [x,y]
  exact (Bool.and_eq_true_iff.mp a).2
end Packet

end LineBox
