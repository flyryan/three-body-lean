module

public import ThreeBody.SpaceRarityShield

/-! # Low part, forbidden part, and a possible disconnected part -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull

def excess (_ d : Hull) := (40*d-13).below
def tall (_ d : Hull) := (4*d-1).above
def nearEdge (t d : Hull) := (4*d-1).below || (40*d-13).above || (d-11*t).above
def farEdge (t d : Hull) := (4*d-1).below || (40*d-13).above || (d-11*t).below

def negativeSpeed (a n _r t d : Hull) := (bP3 a n t d).below
def speedSlack (a n r t d : Hull) :=
  let s := pace a n t d
  s.above && (s^2-load a n r t d).above
def covered (_a _n r t d : Hull) := (d-9*t).above && (6*r-1).below

variable {A T D : Hull} {a n t d : ℝ}

lemma quarter (hd : D.holds d) : (4*D-1).holds (4*d-1) :=
  sub_ok (times_ok (num 4) hd) first

lemma edge (hd : D.holds d) : (40*D-13).holds (40*d-13) :=
  sub_ok (times_ok (num 40) hd) (num 13)

lemma eleven (ht : T.holds t) (hd : D.holds d) :
    (D-11*T).holds (d-11*t) := sub_ok hd (times_ok (num 11) ht)

lemma Cell.slack (h : Cell a n t d A T D)
    (hw : Hull.speedSlack A (bshare A T D) (locationBox A T D) T D=true) :
    0<Narrow.P3 a n t d ∧
    (1+Arc.press a n t/11)^2*(d-t)^2*a*t*n < (Narrow.P3 a n t d/7082460)^2 := by
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hw
  have ha := pace_ok h.mean h.share h.time h.angle
  have hb := load_ok h.mean h.share h.press h.time h.angle
  exact ⟨by linarith only [ha.above hp],sub_pos.mp ((sub_ok (pow_ok ha 2) hb).above hq)⟩

end Hull

namespace Arc

def outerTest := Hull.apply (Hull.screen Hull.excess Hull.negativeSpeed)
def lowerTest := Hull.apply (Hull.screen Hull.tall Hull.speedSlack)
def coverTest := Hull.apply (Hull.screen Hull.nearEdge Hull.covered)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
