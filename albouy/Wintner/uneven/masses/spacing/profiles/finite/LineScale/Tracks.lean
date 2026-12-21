module

public import LineScale.Inputs

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


structure Tracks (p : Params R) (a : State R) (t : Fin 6 → Tape) (n : ℕ) : Prop where
  x : Fits (cal p) false (fun j=>(t j).x) a.x (n+1)
  z : Fits (cal p) false (fun j=>(t j).z) a.z (n+1)
  c : Fits (cal p) true (fun j=>(t j).c) a.c (n+1)
  y : Fits (cal p) false (fun j=>(t j).y) a.y (n+1)
  h : Fits (cal p) false (fun j=>(t j).h) a.h (n+1)
  u : Fits (cal p) true (fun j=>(t j).u) a.u (n+1)
  v : Fits (cal p) true (fun j=>(t j).v) a.v (n+1)
  f : Fits (cal p) true (fun j=>(t j).f) a.f (n+1)
  j : Fits (cal p) true (fun j=>(t j).j) a.j (n+1)
  d : Fits (cal p) false (fun j=>(t j).d) (a.rad p) n
  ra : Large (cal p) false (fun j=>(t j).a) a.rad3 n
  rb : Large (cal p) false (fun j=>(t j).b) a.rad5 n
  g : Fits (cal p) false (fun j=>(t j).g) (a.my p) n
  m : Fits (cal p) false (fun j=>(t j).m) (a.mh p) n
  r : Fits (cal p) true (fun j=>(t j).r) (a.r p) n
  s : Fits (cal p) true (fun j=>(t j).s) (a.s p) n
  q : Large (cal p) true (fun j=>(t j).q) (a.qr p) n
  rp : Large (cal p) true (fun j=>(t j).p) (a.qs p) n
  e : Fits (cal p) true (fun j=>(t j).e) a.lo n
  l : Fits (cal p) true (fun j=>(t j).l) a.hi n

variable {p : Params R} {a : State R} {t : Fin 6 → Tape} {n : ℕ}

omit [CharZero R]


@[simp] lemma cv_zero (f g : Series R) : cv f g 0=f 0*g 0 := by simp [cv]

set_option linter.unusedSimpArgs false in
lemma init_tracks (p : Params R) (z : Origin a) : Tracks p a (fun _=>init) 0 := by
  constructor
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.x.1,z.x.2]
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.z.1,z.z.2]
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.c.1,z.c.2]
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.y.1,z.y.2]
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.h.1,z.h.2]
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.u.1,z.u.2]
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.v.1,z.v.2]
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.f.1,z.f.2]
  · intro i h
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;>
      simp [init,put,small0,small1,large0,Same,cal,z.j.1,z.j.2]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.rad,z.x.1,z.z.1]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,z.rad3]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,z.rad5]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.my,z.h.1]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.mh,z.y.1,z.h.1]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.r,State.second,z.c.1,z.y.1,z.h.1,z.v.1,z.j.1]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.s,State.first,State.second,z.c.1,z.y.1,z.h.1,z.v.1,z.j.1,z.u.1,z.f.1]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.qr,State.r,State.second,z.c.1,z.y.1,z.h.1,z.v.1,z.j.1]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.qs,State.s,State.first,State.second,z.c.1,z.y.1,z.h.1,z.v.1,z.j.1,z.u.1,z.f.1]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.lo,z.f.1,z.u.1]
  · intro i h
    obtain rfl:=Nat.eq_zero_of_le_zero h
    simp [init,put,small0,small1,large0,Same,cal,State.hi,z.j.1,z.v.1]

end

end LineScale
