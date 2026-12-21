module

public import LineScale.Auxiliary

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


namespace Tracks
variable {p : Params R} {a : State R} {t : Fin 6 → Tape} {n : ℕ}

lemma pushx (l : Tracks p a t n) (g : Law p a) : Fits (cal p) false (fun j=>(nextTape t n j).x) a.x ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.x _ le_rfl)
  exact l.x.next ((e.add (l.x.mixed (l.rad3 g) (by omega) (.left false)).neg).cast
    (by rw [g.pushx (n+1) (by omega),gain_kick _ _ (by omega)];unfold State.loadx;ring1))

lemma pushz (l : Tracks p a t n) (g : Law p a) : Fits (cal p) false (fun j=>(nextTape t n j).z) a.z ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.z _ le_rfl)
  exact l.z.next ((e.add (l.z.mixed (l.rad3 g) (by omega) (.left false)).neg).cast
    (by rw [g.pushz (n+1) (by omega),gain_kick _ _ (by omega)];unfold State.loadz;ring1))

lemma pushy (l : Tracks p a t n) (g : Law p a) : Fits (cal p) false (fun j=>(nextTape t n j).y) a.y ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.y _ le_rfl)
  exact l.y.next ((e.add (l.my.mixed (l.rad3 g) (by omega) (.left false))).cast
    (by rw [g.pushy (n+1) (by omega),gain_kick _ _ (by omega)];rfl))

lemma pushh (l : Tracks p a t n) (g : Law p a) : Fits (cal p) false (fun j=>(nextTape t n j).h) a.h ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.h _ le_rfl)
  exact l.h.next ((e.add (l.mh.mixed (l.rad3 g) (by omega) (.left false))).cast
    (by rw [g.pushh (n+1) (by omega),gain_kick _ _ (by omega)];rfl))

lemma pushc (l : Tracks p a t n) (g : Law p a) : Fits (cal p) true (fun j=>(nextTape t n j).c) a.c ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.c _ le_rfl)
  have x:=l.c.mixed (l.rad3 g) (by omega) (.right true)
  have y:=(in_b p).times (l.h.mixed (l.rad3 g) (by omega) (.left false))
  exact l.c.next (((e.add x.neg).add y).cast
    (by rw [g.pushc (n+1) (by omega),gain_kick _ _ (by omega)];unfold State.loadc;ring1))

end Tracks

end

end LineScale
