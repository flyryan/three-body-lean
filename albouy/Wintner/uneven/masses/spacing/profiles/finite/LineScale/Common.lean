module

public import LineScale.Tracks

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


def nextTape (t : Fin 6 → Tape) (n : ℕ) (j : Fin 6) := step (six j.val) (t j) (n+1)

namespace Tracks
variable {p : Params R} {a : State R} {t : Fin 6 → Tape} {n : ℕ}


omit [CharZero R] in
lemma radius (l : Tracks p a t n) : Fits (cal p) false (fun j=>(nextTape t n j).d) (a.rad p) (n+1) := by
  have x:=l.x.cross l.x (by omega) (.left false)
  have z:=l.z.cross l.z (by omega) (.left false)
  exact l.d.next ((x.add ((in_w p).mul z)).cast (by unfold State.rad;ring1))

lemma rad3 (l : Tracks p a t n) (g : Law p a) : Large (cal p) false (fun j=>(nextTape t n j).a) a.rad3 (n+1) := by
  have h:= l.radius.inverse l.ra 3 (by omega) g.rad3
  exact l.ra.next (h.cast (by rw [g.inv3 _ (by omega)]))

lemma rad5 (l : Tracks p a t n) (g : Law p a) : Large (cal p) false (fun j=>(nextTape t n j).b) a.rad5 (n+1) := by
  have h:= l.radius.inverse l.rb 5 (by omega) g.rad5
  exact l.rb.next (h.cast (by rw [g.inv5 _ (by omega)]))

omit [CharZero R] in
lemma my (l : Tracks p a t n) : Fits (cal p) false (fun j=>(nextTape t n j).g) (a.my p) (n+1) :=
  l.g.next (((in_n p).mul (l.h _ le_rfl)).neg.cast (by unfold State.my;ring1))

omit [CharZero R] in
lemma mh (l : Tracks p a t n) : Fits (cal p) false (fun j=>(nextTape t n j).m) (a.mh p) (n+1) :=
  l.m.next (((l.y _ le_rfl).add ((in_k p).mul (l.h _ le_rfl)).neg).cast
    (by unfold State.mh;ring1))

omit [CharZero R] in
lemma first (l : Tracks p a t n) :
    Same (cal p) true (fun j=>cross (n+1) (t j).x (t j).u +
      Pack.w*cross (n+1) (t j).z (t j).f) (gain R (n+1)*a.first p (n+1)) :=
  ((l.x.cross l.u (by omega) (.left true)).add
    ((in_w p).mul (l.z.cross l.f (by omega) (.left true)))).cast (by unfold State.first;ring1)

omit [CharZero R] in
lemma second (l : Tracks p a t n) :
    Same (cal p) true (fun j=>cross (n+1) (t j).x (t j).v +
      Pack.w*cross (n+1) (t j).z (t j).j) (gain R (n+1)*a.second p (n+1)) :=
  ((l.x.cross l.v (by omega) (.left true)).add
    ((in_w p).mul (l.z.cross l.j (by omega) (.left true)))).cast (by unfold State.second;ring1)

end Tracks

end

end LineScale
