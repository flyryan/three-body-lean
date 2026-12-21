module

public import LineScale.Common

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


namespace Tracks
variable {p : Params R} {a : State R} {t : Fin 6 → Tape} {n : ℕ}


lemma force_y (l : Tracks p a t n) (g : Law p a) : Fits (cal p) true (fun j=>(nextTape t n j).r) (a.r p) (n+1) := by
  have yy:=Match.halfMid (i:=n+1) (l.y.cut (by omega)) (l.y.cut (by omega))
    (by omega) g.y.1 g.y.1
  have yh:=Match.inside (i:=n+1) (l.y.cut (by omega)) (l.h.cut (by omega))
    (by omega) g.y.1 g.h.1 (.left false)
  have hh:=Match.halfMid (i:=n+1) (l.h.cut (by omega)) (l.h.cut (by omega))
    (by omega) g.h.1 g.h.1
  have m:=l.c.cross l.my (by omega) (.right true)
  exact l.r.next (((((m.add ((in_a p).times yy)).add ((in_p p).times yh)).add
    ((in_l p).times hh)).add ((in_n p).mul l.second).neg).cast (by unfold State.r;ring1))

lemma force_z (l : Tracks p a t n) (g : Law p a) : Fits (cal p) true (fun j=>(nextTape t n j).s) (a.s p) (n+1) := by
  have yh:=Match.inside (i:=n+1) (l.y.cut (by omega)) (l.h.cut (by omega))
    (by omega) g.y.1 g.h.1 (.left false)
  have hh:=Match.halfMid (i:=n+1) (l.h.cut (by omega)) (l.h.cut (by omega))
    (by omega) g.h.1 g.h.1
  have m:=l.c.cross l.mh (by omega) (.right true)
  exact l.s.next (((((m.add ((in_d p).times yh)).add ((in_e p).times hh)).add
    l.first).add ((in_k p).mul l.second).neg).cast (by unfold State.s;ring1))

lemma qr (l : Tracks p a t n) (g : Law p a) : Large (cal p) true (fun j=>(nextTape t n j).q) (a.qr p) (n+1) :=
  l.q.next (((l.force_y g).mixed (l.rad5 g) (by omega) (.right true)).cast
    (by rw [full,ite_eq_right (by omega : n+1 ≠ 0)];rfl))

lemma qs (l : Tracks p a t n) (g : Law p a) : Large (cal p) true (fun j=>(nextTape t n j).p) (a.qs p) (n+1) :=
  l.rp.next (((l.force_z g).mixed (l.rad5 g) (by omega) (.right true)).cast
    (by rw [full,ite_eq_right (by omega : n+1 ≠ 0)];rfl))

omit [CharZero R] in
lemma lo (l : Tracks p a t n) : Fits (cal p) true (fun j=>(nextTape t n j).e) a.lo (n+1) :=
  l.e.next (((l.x.cross l.f (by omega) (.left true)).add
    (l.z.cross l.u (by omega) (.left true)).neg).cast (by unfold State.lo;ring1))

omit [CharZero R] in
lemma hi (l : Tracks p a t n) : Fits (cal p) true (fun j=>(nextTape t n j).l) a.hi (n+1) :=
  l.l.next (((l.x.cross l.j (by omega) (.left true)).add
    (l.z.cross l.v (by omega) (.left true)).neg).cast (by unfold State.hi;ring1))

end Tracks

end

end LineScale
