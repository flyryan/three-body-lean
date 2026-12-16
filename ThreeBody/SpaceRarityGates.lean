module

public import ThreeBody.SpaceRarityScreen

/-! # Regions and tests for the transition diagram -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

def left (t d : Hull) := (2*d-19*t).below
def right (t d : Hull) := (2*d-19*t).above
def later (t d : Hull) := (2*d-21*t).above
def earlier (t d : Hull) := (2*d-21*t).below

def sides (t d : Hull) :=
  right t d || ((256*t-1).above && (2048*t-29).below && (64*d-7).below)
def outside (t d : Hull) :=
  left t d || (earlier t d && (2048*t-14).above && (2048*t-21).below)
def lower (t d : Hull) := later t d || (2048*t-15).misses
def upper (t d : Hull) := right t d || (2048*t-19).misses
def center (t d : Hull) := left t d || later t d || (4096*t-33).misses
def floor (t d : Hull) := right t d || (2048*t-15).below || (2048*t-19).above
def ceiling (t d : Hull) := right t d || (2048*t-19).below
def far (t d : Hull) :=
  (2048*t-19).above && (left t d || later t d || (2048*t-21).above)
def highStrip (t d : Hull) :=
  left t d || later t d || (2048*t-14).below || (2048*t-21).above
def lowStrip (t d : Hull) :=
  left t d || later t d || (4096*t-30).below || (4096*t-33).above

def plusU (a n _r t d : Hull) := (bP8 a n t d).above
def plusV (a n _r t d : Hull) := (bswing a n t d).above
def minusV (a n _r t d : Hull) := (bswing a n t d).below
def belowBoth (a n _r t d : Hull) :=
  let w := a*(1024*t)^4
  (bswing a n t d).misses ||
    ((w-86*(n*n)).below && (w-(67+500*d)*(n*n)).below && (bP8 a n t d).below)
def aboveOne (a n _r t d : Hull) :=
  let w := a*(1024*t)^4
  (bP8 a n t d).misses || (w-86*(n*n)).above || (w-(67+500*d)*(n*n)).above

def trend (a n r t d : Hull) :=
  let v := skew t d
  let w := (force a n r t d).u/bden t d
  (2*a*c₀ t+n*c₁ t)*w-4*a*n*(c₀ t+c₁ t*v)+(n-2*a*v)*(force a n r t d).v

def grows (a n r t d : Hull) := (trend a n r t d).above

def lifts (a n r t d : Hull) :=
  (pivot a n r t d).above && (4*d-3*t).above &&
    (crossing a n r t d Arc.rock).speed.above

def falls (a n r t d : Hull) :=
  (pivot a n r t d).above && (4*d-3*t).above &&
    (crossing a n r t d Arc.slide).speed.below && (inspect a n r t d Arc.rock).speed.below

variable {T D : Hull} {k t : ℝ}

lemma track (ht : T.holds t) (hd : D.holds (k*t)) :
    (2*D-19*T).holds (2*(k*t)-19*t) :=
  sub_ok (times_ok (num 2) hd) (times_ok (num 19) ht)

lemma track' (ht : T.holds t) (hd : D.holds (k*t)) :
    (2*D-21*T).holds (2*(k*t)-21*t) :=
  sub_ok (times_ok (num 2) hd) (times_ok (num 21) ht)

lemma mark (i j : ℕ) [i.AtLeastTwo] [j.AtLeastTwo] (ht : T.holds t) :
    (OfNat.ofNat i*T-OfNat.ofNat j).holds (OfNat.ofNat i*t-OfNat.ofNat j) :=
  sub_ok (times_ok (num i) ht) (num j)

end Hull

namespace Arc

def wall := Hull.apply (Hull.screen Hull.sides Hull.plusU)
def exterior := Hull.apply (Hull.screen Hull.outside Hull.plusU)
def under := Hull.apply (Hull.screen Hull.lower Hull.plusV)
def over := Hull.apply (Hull.screen Hull.upper Hull.minusV)
def betweenLines := Hull.apply (Hull.screen Hull.center Hull.minusV)
def spanLow := Hull.apply (Hull.screen Hull.floor Hull.belowBoth)
def spanHigh := Hull.apply (Hull.screen Hull.ceiling Hull.aboveOne)
def ascent := Hull.apply (Hull.screen Hull.far Hull.grows)
def gain := Hull.apply (Hull.screen Hull.highStrip Hull.lifts)
def fall := Hull.apply (Hull.screen Hull.lowStrip Hull.falls)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
