module

public import ThreeBody.SpaceRarityGates

/-! # The nonzero-slope trial on the moving branch -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

def pitch (a n t d : Hull) := -bP6 a n t d/bP7 a n t d

def cost (a n t d : Hull) :=
  let m := pitch a n t d
  bP9 a n t+bP10 a n t*m+bP11 a n t*m*m

def amount (a n t d : Hull) := -bP8 a n t d/cost a n t d

def strain (r t d : Hull) := (1+r/11)*(d-t)
def slack (a n t d : Hull) :=
  pace a n t d-n*amount a n t d*(3/2+2*(pitch a n t d)^2/5)

def even (a n r t d : Hull) :=
  let b := t*n
  let m := pitch a n t d
  (1-a-b)*slack a n t d+2*strain r t d*a*b-
    n*amount a n t d*((3/2+m)^2*a+(3/2-m)^2*b)

def odd (a n r t d : Hull) :=
  (1-a-t*n)*strain r t d+2*slack a n t d+
    2*n*amount a n t d*(9/4-(pitch a n t d)^2)

def enough (a n r t d : Hull) :=
  let u := slack a n t d
  let e := even a n r t d
  let o := odd a n r t d
  u.above && (u^2-load a n r t d).above && e.above && (e^2-a*(t*n)*o^2).above

def unlock (a n r t d : Hull) :=
  (bswing a n t d).misses ||
    ((bP7 a n t d).above && (cost a n t d).above &&
      ((bP8 a n t d).above || enough a n r t d))

variable {A T D : Hull} {k t : ℝ}

namespace Inputs

lemma pitch_ok (h : Inputs k t A T D) (hz : Zone k t)
    (h₇ : (bP7 A (bshare A T D) T D).above=true) :
    (pitch A (bshare A T D) T D).holds (Locator.slopeCoeff k (location k t) t) := by
  simp only [Locator.slopeCoeff,hz.inverse.1,hz.inverse.2]
  refine div_ok (neg_ok ?_) ?_ h₇
  · rw [holds,band_P6]
    exact Narrow.nearP6 h.mean h.mate h.time h.angle
  rw [holds,band_P7]
  exact Narrow.nearP7 h.mean h.mate h.time h.angle

lemma cost_ok (h : Inputs k t A T D) (hz : Zone k t)
    (h₇ : (bP7 A (bshare A T D) T D).above=true) :
    (cost A (bshare A T D) T D).holds (Locator.turnCoeff k (location k t) t) := by
  have hm := h.pitch_ok hz h₇
  simp only [Locator.turnCoeff,Narrow.form,hz.inverse.1,hz.inverse.2,mul_one]
  refine plus_ok (plus_ok ?_ (times_ok ?_ hm)) (times_ok (times_ok ?_ hm) hm)
  · rw [holds,band_P9]
    exact Narrow.nearP9 h.mean h.mate h.time
  · rw [holds,band_P10]
    exact Narrow.nearP10 h.mean h.mate h.time
  rw [holds,band_P11]
  exact Narrow.nearP11 h.mean h.mate h.time

lemma amount_ok (h : Inputs k t A T D) (hz : Zone k t)
    (h₇ : (bP7 A (bshare A T D) T D).above=true)
    (hp : (cost A (bshare A T D) T D).above=true) :
    (amount A (bshare A T D) T D).holds (Locator.demand k (location k t) t) := by
  refine div_ok (neg_ok ?_) (h.cost_ok hz h₇) hp
  rw [Locator.residual,hz.inverse.1,hz.inverse.2,←rock_eq]
  exact h.rock

end Inputs
end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
