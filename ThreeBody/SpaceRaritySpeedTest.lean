module

public import ThreeBody.SpaceRarityDerivative

/-! # A checked interval test of the full derivative -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

def tangentBox (a n r t d : Hull) : Row Hull :=
  let x := rate a n r t d
  Expr.run point ⟨a,x.u,0⟩ ⟨n,x.v,0⟩ ⟨t,t,0⟩ ⟨d,d,0⟩ budget

def speedAmount (a n r t d : Hull) :=
  let x := rate a n r t d
  2*n*(11+2*r)*x.w+r*(11+r)*(3*x.v-n)

def loss (a n r t d : Hull) := (tangentBox a n r t d).speed/7082460

def fallsOff (a n r t d : Hull) :=
  let y := loss a n r t d
  let b := 5*(d-t)*speedAmount a n r t d
  (pivot a n r t d).above && y.below &&
    ((11616*y)^2*(4*d-3*t)^3-n*b^2).above

variable {k t : ℝ} {A N R T D : Hull}

lemma tail_data (ha : A.holds (Arc.track k t)) (hn : N.holds (gapRate k t))
    (hr : R.holds (pressureAt k t)) (ht : T.holds t) (hd : D.holds (k*t))
    (he : (bden T D).above=true) (hp : (pivot A N R T D).above=true) :
    (speedAmount A N R T D).holds (loadFactor k t) ∧ (loss A N R T D).holds (changeRate k t) := by
  have hx := rate_ok ha hn hr ht hd he hp
  constructor
  · exact plus_ok
      (times_ok (times_ok (times_ok (num 2) hn) (plus_ok (num 11) (times_ok (num 2) hr))) hx.w)
      (times_ok (times_ok hr (plus_ok (num 11) hr)) (sub_ok (times_ok (num 3) hx.v) hn))
  have hj : Covers (tangentBox A N R T D) (Arc.tangent k t budget) := by
    unfold tangentBox Arc.tangent
    apply Covers.run
    · exact ⟨ha,hx.u,nil⟩
    · exact ⟨hn,hx.v,nil⟩
    · exact ⟨ht,ht,nil⟩
    exact ⟨hd,hd,nil⟩
  exact div_ok hj.speed (num 7082460) (by decide +kernel)

lemma Cell.descends (h : Cell (Arc.track k t) (gapRate k t) t (k*t) A T D) (hz : Domain k t)
    (he : fallsOff A (bshare A T D) (locationBox A T D) T D=true) : differenceRate k t<0 := by
  simp only [fallsOff,Bool.and_eq_true] at he
  obtain ⟨hf,hg⟩ := tail_data h.mean h.share h.press h.time h.angle h.denom he.1.1
  apply hz.downward (hg.below he.1.2)
  have hl := sub_ok (times_ok (num 4) h.angle) (times_ok (num 3) h.time)
  have hs := times_ok (times_ok (num 5) (sub_ok h.angle h.time)) hf
  have hi := times_ok (pow_ok (times_ok (num 11616) hg) 2) (pow_ok hl 3)
  exact sub_pos.mp ((sub_ok hi (times_ok h.share (pow_ok hs 2))).above he.2)

end Hull

namespace Arc

def paceTest := Hull.apply (Hull.screen Hull.farEdge Hull.fallsOff)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
