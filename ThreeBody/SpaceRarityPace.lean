module

public import ThreeBody.SpaceRarityInvert

/-! # A single enclosure for the speed and kinetic load -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

variable {A N R T D : Hull} {a n r t d k : ℝ}

lemma pow_ok (h : A.holds a) (m : ℕ) : (A^m).holds (a^m) := by
  rw [holds,band_pow]
  exact Band.pow h m

lemma p3_ok (ha : A.holds a) (hn : N.holds n) (ht : T.holds t) (hd : D.holds d) :
    (bP3 A N T D).holds (Narrow.P3 a n t d) := by
  rw [holds,band_P3]
  exact Narrow.nearP3 ha hn ht hd

def pace (a n t d : Hull) := bP3 a n t d/7082460

def load (a n r t d : Hull) := (1+r/11)^2*(d-t)^2*a*t*n

lemma pace_ok (ha : A.holds a) (hn : N.holds n) (ht : T.holds t) (hd : D.holds d) :
    (pace A N T D).holds (Narrow.P3 a n t d/7082460) :=
  div_ok (p3_ok ha hn ht hd) (num 7082460) (by decide +kernel)

lemma load_ok (ha : A.holds a) (hn : N.holds n) (hr : R.holds r)
    (ht : T.holds t) (hd : D.holds d) :
    (load A N R T D).holds ((1+r/11)^2*(d-t)^2*a*t*n) :=
  times_ok (times_ok (times_ok (times_ok
    (pow_ok (plus_ok first (div_ok hr (num 11) (by decide +kernel))) 2)
    (pow_ok (sub_ok hd ht) 2)) ha) ht) hn

structure Inputs (k t : ℝ) (A T D : Hull) : Prop where
  mean : A.holds (axis k t)
  time : T.holds t
  angle : D.holds (k*t)
  denom : (bden T D).above=true

def locationBox (a t d : Hull) := bpress a (bshare a t d) t

lemma Inputs.mate (h : Inputs k t A T D) :
    (bshare A T D).holds (Arc.mate k t) := share_ok h.mean h.time h.angle h.denom

lemma Inputs.press (h : Inputs k t A T D) :
    (locationBox A T D).holds (location k t) := press_ok h.mean h.mate h.time

lemma Inputs.pace (h : Inputs k t A T D) (hz : Zone k t) :
    (Hull.pace A (bshare A T D) T D).holds (Locator.pace k (location k t) t) := by
  rw [Locator.pace,hz.inverse.1,hz.inverse.2]
  exact pace_ok h.mean h.mate h.time h.angle

lemma Inputs.load (h : Inputs k t A T D) (hz : Zone k t) :
    (Hull.load A (bshare A T D) (locationBox A T D) T D).holds
      (Locator.loadSq k (location k t) t) := by
  rw [Locator.loadSq,hz.inverse.1,hz.inverse.2]
  exact load_ok h.mean h.mate h.press h.time h.angle

lemma Inputs.coarse (h : Zone k t) : Inputs k t (get broad) (get middle) (get bearing) :=
  ⟨of_get h.bounds.1,of_get h.bounds.2.1,of_get h.bounds.2.2,by decide +kernel⟩

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
