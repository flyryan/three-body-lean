module

public import LineScale.Variations

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


variable {p : Params R} {a : State R}

omit [CharZero R] in
lemma Origin.lo (g : Origin a) : a.lo 0=0 := by simp [State.lo,g.f.1,g.u.1]
omit [CharZero R] in
lemma Origin.hi (g : Origin a) : a.hi 0=0 := by simp [State.hi,g.j.1,g.v.1]

theorem Law.volume (g : Law p a) {i : ℕ} (b : 0 < i) :
    ∑ j : Fin 6,(cal p).u j * entry p.k p.n p.w i j.val = gain R i*a.vol i := by
  have l:=Tracks.stage g (i-1)
  have d:=Match.inside (l.y.cut (Nat.le_succ _)) l.l b g.y.1 g.toOrigin.hi (.left true)
  have e:=Match.inside (l.h.cut (Nat.le_succ _)) l.e b g.h.1 g.toOrigin.lo (.left true)
  exact (d.add e.neg).cast (show gain R i*cv a.y a.hi i + -(gain R i*cv a.h a.lo i) =
    gain R i*a.vol i from by rw [State.vol];ring1)

/-- At an arbitrary characteristic-zero specialization of the squared normal
scale, vanishing of the volume variation through order 23 forces all six
amplitudes to vanish. This is a statement about the scalar series. -/
theorem response (g : Law p a) (hn : p.n≠0)
    (v : ∀ i,6 ≤ i → i≤23 → a.vol i=0) :
    p.b=0 ∧ p.a=0 ∧ p.d=0 ∧ p.p=0 ∧ p.l=0 ∧ p.e=0 := by
  apply cal_zero
  apply independent (x:=p.k) (z:=p.w) hn
  intro i m l
  rw [g.volume (by omega : 0 < i),v i m l,mul_zero]

theorem witness (g : Law p a) (hn : p.n≠0)
    (o : ¬(p.b=0 ∧ p.a=0 ∧ p.d=0 ∧ p.p=0 ∧ p.l=0 ∧ p.e=0)) :
    ∃ i,6 ≤ i ∧ i≤23 ∧ a.vol i≠0 := by
  by_contra! e
  exact o (response g hn e)

#print axioms response
#print axioms witness

end

end LineScale
