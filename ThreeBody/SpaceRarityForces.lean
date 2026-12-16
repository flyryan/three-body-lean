module

public import ThreeBody.SpaceRaritySolve

/-! # Twice differentiating the implicit equations with interval inputs -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc
variable {A N R T D : Hull} {a n r t d : ℝ}

lemma force_ok (ha : A.holds a) (hn : N.holds n) (hr : R.holds r)
    (ht : T.holds t) (hd : D.holds d) :
    Encloses (force A N R T D) (Arc.force a n r t d) :=
  ⟨sub_ok (times_ok (sub_ok (times_ok (num 525) ha) (num 225)) hd)
      (times_ok (times_ok (sub_ok (num 375) (times_ok (num 1050) hd)) ht) hn),
   times_ok ht (plus_ok (plus_ok (neg_ok (num 30)) (times_ok (num 150) ha))
      (times_ok (sub_ok (times_ok (num 100) ht) (num 36)) hn)),
   times_ok (times_ok (times_ok (neg_ok (num 4)) ha) hr) hn⟩

lemma repeat_ok {X : Triple Hull} {x : Triple ℝ} (ha : A.holds a) (hn : N.holds n)
    (hr : R.holds r) (ht : T.holds t) (hd : D.holds d) (hx : Encloses X x) :
    Encloses (repeatForce A N R T D X) (Arc.repeatForce a n r t d x) := by
  refine ⟨?_,?_,?_⟩
  · exact sub_ok (sub_ok (plus_ok (times_ok (sub_ok (times_ok (num 525) ha) (num 225)) hd)
      (times_ok (times_ok (num 1050) hd) hx.u))
      (times_ok (times_ok (sub_ok (num 375) (times_ok (num 2100) hd)) ht) hn))
      (times_ok (times_ok (times_ok (num 2) (sub_ok (num 375)
        (times_ok (num 1050) hd))) ht) hx.v)
  · exact times_ok ht (plus_ok (plus_ok (plus_ok (plus_ok (neg_ok (num 30))
      (times_ok (num 150) ha)) (times_ok (sub_ok (times_ok (num 200) ht) (num 36)) hn))
      (times_ok (num 300) hx.u)) (times_ok (times_ok (num 2)
        (sub_ok (times_ok (num 100) ht) (num 36))) hx.v))
  exact sub_ok (sub_ok (times_ok (times_ok (times_ok (num 4) ha) hx.w) hx.v)
    (times_ok (sub_ok (times_ok (num 4) ha) hx.u)
      (plus_ok (times_ok hr hx.v) (times_ok hn hx.w))))
    (times_ok (times_ok (times_ok (num 4) hr) hn) hx.u)

lemma rate_ok (ha : A.holds a) (hn : N.holds n) (hr : R.holds r)
    (ht : T.holds t) (hd : D.holds d)
    (he : (bden T D).above=true) (hp : (pivot A N R T D).above=true) :
    Encloses (rate A N R T D) (Arc.rate a n r t d) :=
  solve_ok ha hn hr ht hd (force_ok ha hn hr ht hd) he hp

lemma bend_ok (ha : A.holds a) (hn : N.holds n) (hr : R.holds r)
    (ht : T.holds t) (hd : D.holds d)
    (he : (bden T D).above=true) (hp : (pivot A N R T D).above=true) :
    Encloses (bend A N R T D) (Arc.bend a n r t d) :=
  solve_ok ha hn hr ht hd (repeat_ok ha hn hr ht hd (rate_ok ha hn hr ht hd he hp)) he hp

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
