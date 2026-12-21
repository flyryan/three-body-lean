module

public import LineRecast.Edges

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open LineSeries
variable {R S : Type}
variable [Zero R] [Add R] [Sub R] [Mul R] [Zero S] [Add S] [Sub S] [Mul S]

open Four (Label)

structure Tracks (f : Link R S) (x : Diagram R) (y : Diagram S) : Prop where
  unit : f.ok x.unit y.unit
  half : f.ok x.half y.half
  u : f.ok x.u y.u
  v : f.ok x.v y.v
  gap : ∀ i j,f.ok (x.gap i j) (y.gap i j)
  mass : ∀ i,f.ok (x.mass i) (y.mass i)
  d : f.ok x.d y.d
  t : f.ok x.t y.t
  e : f.ok x.e y.e
  g : f.ok x.g y.g

variable {f : Link R S} {x : Diagram R} {y : Diagram S}

namespace Tracks
variable (b : Tracks f x y)
include b

lemma project {v : Label→R} {w : Label→S} (h : ∀ i,f.ok (v i) (w i)) (c : Slot) :
    f.ok (x.project v c) (y.project w c) := by
  have a:=f.times (f.minus (h 1) (h 0)) b.half
  have m:=f.minus (f.minus (h 2) (h 0)) (f.times b.u a)
  have z:=f.minus (f.minus (h 3) (h 0)) (f.times b.v a)
  cases c
  · exact a
  · exact f.minus (f.times b.g m) (f.times b.e z)
  · exact f.minus (f.times b.d z) (f.times b.t m)

lemma rel {r s : R} {u v : S} (a : f.ok r u) (c : f.ok s v) (i j : Label) :
    f.ok (x.rel r s i j) (y.rel u v i j) := by
  have h (k : Label) : f.ok (![0,0,r,s] k) (![0,0,u,v] k) := by
    fin_cases k
    · exact f.zero
    · exact f.zero
    · exact a
    · exact c
  exact f.times (f.minus (h j) (h i)) (b.gap i j)

lemma edge (r s : ℕ) (i j : Label) :
    f.ok (x.edge r s i j) (y.edge r s i j) := by
  have m:=f.times (b.mass j) (f.times (b.gap i j) (b.gap i j))
  have h:=f.times (lift_pow f b.unit (b.rel b.d b.t i j) r)
    (lift_pow f b.unit (b.rel b.e b.g i j) s)
  unfold Diagram.edge
  split
  · exact f.times m h
  · exact f.times (f.minus f.zero m) h

lemma moves {r : R} {s : S} (h : f.ok r s) : Moves f (x.start r) (y.start s) := by
  refine ⟨h,fun i j c=>b.project (fun k=>?_) c⟩
  have l:=b.edge i j k
  exact f.plus (f.plus (f.plus (l 0) (l 1)) (l 2)) (l 3)

end Tracks

theorem transport {C : ℤ→R} {D : ℤ→S} (h : ∀ z,f.ok (C z) (D z))
    {r m l : R} {s n k : S} (u : f.ok r s) (v : f.ok m n) (w : f.ok l k) (b : Bool) :
    Moves f (tip C b r m l) (tip D b s n k) := by
  apply Tracks.moves _ w
  refine ⟨h 1,h 34,h 3,h 6,fun i j=>h _,fun i=>f.plus (f.times (h _) v)
    (f.times (h _) w),?_,?_,?_,?_⟩
  all_goals cases b <;> first | exact u | exact h 1 | exact h (-1) | exact f.zero

end

end LineRecast
