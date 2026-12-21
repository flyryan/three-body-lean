module

public import LineScale.Columns

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


namespace Tracks
variable {p : Params R} {a : State R} {t : Fin 6 → Tape} {n : ℕ}

lemma pushu (l : Tracks p a t n) (g : Law p a) : Fits (cal p) true (fun j=>(nextTape t n j).u) a.u ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.u _ le_rfl)
  have j:=(in_n p).mul (l.v.mixed (l.rad3 g) (by omega) (.right true))
  have s:=(Same.lit 3).mul (l.x.mixed (l.qr g) (by omega) (.left true))
  exact l.u.next (((e.add j.neg).add s.neg).cast
    (by rw [g.pushu (n+1) (by omega),gain_kick _ _ (by omega)];unfold State.loadu;push_cast;ring1))

lemma pushv (l : Tracks p a t n) (g : Law p a) : Fits (cal p) true (fun j=>(nextTape t n j).v) a.v ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.v _ le_rfl)
  have i:=l.u.mixed (l.rad3 g) (by omega) (.right true)
  have j:=(in_k p).mul (l.v.mixed (l.rad3 g) (by omega) (.right true))
  have s:=(Same.lit 3).mul (l.x.mixed (l.qs g) (by omega) (.left true))
  exact l.v.next ((((e.add i).add j.neg).add s.neg).cast
    (by rw [g.pushv (n+1) (by omega),gain_kick _ _ (by omega)];unfold State.loadv;push_cast;ring1))

lemma pushf (l : Tracks p a t n) (g : Law p a) : Fits (cal p) true (fun j=>(nextTape t n j).f) a.f ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.f _ le_rfl)
  have j:=(in_n p).mul (l.j.mixed (l.rad3 g) (by omega) (.right true))
  have s:=(Same.lit 3).mul (l.z.mixed (l.qr g) (by omega) (.left true))
  exact l.f.next (((e.add j.neg).add s.neg).cast
    (by rw [g.pushf (n+1) (by omega),gain_kick _ _ (by omega)];unfold State.loadf;push_cast;ring1))

lemma pushj (l : Tracks p a t n) (g : Law p a) : Fits (cal p) true (fun j=>(nextTape t n j).j) a.j ((n+1)+1) := by
  have e:=(drift_at (cal p) (by omega : 0 < n+1)).mul (l.j _ le_rfl)
  have i:=l.f.mixed (l.rad3 g) (by omega) (.right true)
  have j:=(in_k p).mul (l.j.mixed (l.rad3 g) (by omega) (.right true))
  have s:=(Same.lit 3).mul (l.z.mixed (l.qs g) (by omega) (.left true))
  exact l.j.next ((((e.add i).add j.neg).add s.neg).cast
    (by rw [g.pushj (n+1) (by omega),gain_kick _ _ (by omega)];unfold State.loadj;push_cast;ring1))

lemma advance (l : Tracks p a t n) (g : Law p a) : Tracks p a (nextTape t n) (n+1) :=
  ⟨l.pushx g,l.pushz g,l.pushc g,l.pushy g,l.pushh g,l.pushu g,l.pushv g,
    l.pushf g,l.pushj g,l.radius,l.rad3 g,l.rad5 g,l.my,l.mh,l.force_y g,l.force_z g,
    l.qr g,l.qs g,l.lo,l.hi⟩

theorem stage (g : Law p a) (n : ℕ) :
    Tracks p a (fun j=>engine (six j.val) n) n := by
  induction n with
  | zero=>exact init_tracks p g.toOrigin
  | succ n ih=>exact advance ih g

end Tracks

end

end LineScale
