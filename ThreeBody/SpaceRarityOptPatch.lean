module

public import ThreeBody.SpaceRarityUniform

/-! # Localization of all near-maximal offsets -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

/-- A necessary location for any improvement on a test offset.
The parameter pair consists of t and d = k t. -/
structure Hot (t d : ℝ) : Prop where
  low : 7/10000≤t
  high : t≤11/10000
  left : 295/1000≤d
  right : d≤301/1000

namespace Hull

def central (_a _n _r t d : Hull) :=
  (10000*t-7).above && (10000*t-11).below && (1000*d-295).above && (1000*d-301).below

def locate (a n r t d : Hull) :=
  (100000*r-94006).below || central a n r t d ||
  (bP3 a n t d).below || ((pace a n t d)^2-load a n r t d).below

variable {A T D : Hull} {a n t d : ℝ}

lemma Cell.near (h : Cell a n t d A T D)
    (he : locate A (bshare A T D) (locationBox A T D) T D=true)
    (hg : 94006/100000≤Arc.press a n t) (hc : Arc.Fit a n t d) : Hot t d := by
  have hu := (sub_ok (times_ok (num 100000) h.press) (num 94006)).not_below
    (by linarith only [hg])
  have hv := (p3_ok h.mean h.share h.time h.angle).not_below hc.1
  have hl := load_ok h.mean h.share h.press h.time h.angle
  have hw := (sub_ok (pow_ok (pace_ok h.mean h.share h.time h.angle) 2) hl).not_below
    (sub_nonneg.mpr hc.2)
  simp only [locate,hu,hv,hw,Bool.false_or,Bool.or_false,central,Bool.and_eq_true] at he
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := he
  constructor
  · linarith only [(sub_ok (times_ok (num 10000) h.time) (num 7)).above h₁]
  · linarith only [(sub_ok (times_ok (num 10000) h.time) (num 11)).below h₂]
  · linarith only [(sub_ok (times_ok (num 1000) h.angle) (num 295)).above h₃]
  linarith only [(sub_ok (times_ok (num 1000) h.angle) (num 301)).below h₄]

end Hull

namespace Arc

def hotTest := Hull.apply (Hull.screen (fun _ _ => false) Hull.locate)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
