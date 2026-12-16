module

public import ThreeBody.SpaceRarityPatches

/-! # An interval admitting all positive offset roots -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull

def det (k t : Hull) := 2268-450*t-50000*t^2+52500*k*t^3

def large (k r t : Hull) :=
  63-63*r-(4215+375*r)*t+(525*k*r+7575*k-7500)*t^2+4500*k*t^3

def small (k r t : Hull) :=
  2575+125*r-(525*k*r+7575*k+7500)*t+18000*k*t^2

def mean (k r t : Hull) := large k r t/det k t

def quotient (k r t : Hull) := small k r t/det k t

variable {K R T : Hull} {k r t : ℝ}

lemma det_ok (hk : K.holds k) (ht : T.holds t) : (det K T).holds (Locator.det k t) :=
  plus_ok (sub_ok (sub_ok (num 2268) (times_ok (num 450) ht))
    (times_ok (num 50000) (pow_ok ht 2))) (times_ok (times_ok (num 52500) hk) (pow_ok ht 3))

lemma large_ok (hk : K.holds k) (hr : R.holds r) (ht : T.holds t) :
    (large K R T).holds (Locator.large k r t) :=
  plus_ok (plus_ok (sub_ok (sub_ok (num 63) (times_ok (num 63) hr))
    (times_ok (plus_ok (num 4215) (times_ok (num 375) hr)) ht))
    (times_ok (sub_ok (plus_ok (times_ok (times_ok (num 525) hk) hr)
      (times_ok (num 7575) hk)) (num 7500)) (pow_ok ht 2)))
    (times_ok (times_ok (num 4500) hk) (pow_ok ht 3))

lemma small_ok (hk : K.holds k) (hr : R.holds r) (ht : T.holds t) :
    (small K R T).holds (Locator.small k r t) :=
  plus_ok (sub_ok (plus_ok (num 2575) (times_ok (num 125) hr))
    (times_ok (plus_ok (plus_ok (times_ok (times_ok (num 525) hk) hr)
      (times_ok (num 7575) hk)) (num 7500)) ht))
    (times_ok (times_ok (num 18000) hk) (pow_ok ht 2))

lemma mean_ok (hk : K.holds k) (hr : R.holds r) (ht : T.holds t)
    (he : (det K T).above=true) : (mean K R T).holds (Locator.meanSq k r t) :=
  div_ok (large_ok hk hr ht) (det_ok hk ht) he

lemma quotient_ok (hk : K.holds k) (hr : R.holds r) (ht : T.holds t)
    (he : (det K T).above=true) : (quotient K R T).holds (Locator.quotient k r t) :=
  div_ok (small_ok hk hr ht) (det_ok hk ht) he

def ample (K R T : Hull) : Bool :=
  let a := mean K R T
  let n := quotient K R T
  let g := pace a n T (K*T)
  (det K T).above && n.above && g.above && (g^2-load a n R T (K*T)).above

lemma ample_ok (hk : K.holds k) (hr : R.holds r) (ht : T.holds t) (he : ample K R T=true) :
    0<Locator.quotient k r t ∧ 0<Locator.pace k r t ∧
    Locator.loadSq k r t<Locator.pace k r t^2 := by
  simp only [ample,Bool.and_eq_true] at he
  obtain ⟨⟨⟨hd,hn⟩,hv⟩,hl⟩ := he
  have ha := mean_ok hk hr ht hd
  have hb := quotient_ok hk hr ht hd
  have hp := pace_ok ha hb ht (times_ok hk ht)
  exact ⟨hb.above hn,hp.above hv,sub_pos.mp ((sub_ok (pow_ok hp 2)
    (load_ok ha hb hr ht (times_ok hk ht))).above hl)⟩

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
