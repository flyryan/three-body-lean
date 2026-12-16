module

public import ThreeBody.SpaceRarityFlow

/-! # Interval evaluation of the parameter derivative -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

def crossForce (a n r t d : Hull) : Triple Hull :=
  ⟨(525*a-225+525*t*n)*d,0,-(12*d/(4*d-3*t))*a*r*n⟩

def crossing (a n r t d : Hull) (e : Arc.Expr) : Row Hull :=
  let x := solve a n r t d (crossForce a n r t d)
  Arc.Expr.run point ⟨a,x.u,0⟩ ⟨n,x.v,0⟩ ⟨t,0,0⟩ ⟨d,d,0⟩ e

variable {A N R T D : Hull} {k t : ℝ}

lemma crossForce_ok {a n r d : ℝ} (ha : A.holds a) (hn : N.holds n) (hr : R.holds r)
    (ht : T.holds t) (hd : D.holds d) (hm : (4*D-3*T).above=true) :
    Encloses (crossForce A N R T D) (Arc.side a n r t d) := by
  refine ⟨times_ok (plus_ok (sub_ok (times_ok (num 525) ha) (num 225))
    (times_ok (times_ok (num 525) ht) hn)) hd,?_,?_⟩
  · exact nil
  exact times_ok (times_ok (times_ok (neg_ok (div_ok (times_ok (num 12) hd)
    (sub_ok (times_ok (num 4) hd) (times_ok (num 3) ht)) hm)) ha) hr) hn

lemma crossing_ok (ha : A.holds (axis k t)) (hn : N.holds (mate k t))
    (hr : R.holds (location k t)) (ht : T.holds t) (hd : D.holds (k*t))
    (he : (bden T D).above=true) (hp : (pivot A N R T D).above=true)
    (hm : (4*D-3*T).above=true) (e : Arc.Expr) :
    Covers (crossing A N R T D e) (Arc.flow k t e) := by
  have hx := solve_ok ha hn hr ht hd (crossForce_ok ha hn hr ht hd hm) he hp
  have hz : (0:Hull).holds 0 := by exact nil
  unfold crossing Arc.flow
  apply Covers.run
  · exact ⟨ha,hx.u,hz⟩
  · exact ⟨hn,hx.v,hz⟩
  · exact ⟨ht,hz,hz⟩
  exact ⟨hd,hd,hz⟩

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
