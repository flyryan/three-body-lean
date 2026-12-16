module

public import ThreeBody.SpaceRarityAcross

/-! # Sign tests on portions of the admissible curve -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

/-- The masked portion requires no arithmetic on the curve. Elsewhere the
test need only pass on intervals meeting the admissible graph. -/
def screen (skip : Hull → Hull → Bool) (test : Hull → Hull → Hull → Hull → Hull → Bool)
    (a t d : Hull) : Bool :=
  let n := bshare a t d
  let r := bpress a n t
  (t-d).above || skip t d || ((bden t d).above &&
    (r.below || (bscale a n t d).misses || test a n r t d))

variable {A T D : Hull} {k t : ℝ}

lemma Inputs.rock (h : Inputs k t A T D) :
    (bP8 A (bshare A T D) T D).holds (Arc.moving k t Arc.rock).val := by
  rw [rock_eq,holds,band_P8]
  exact Narrow.nearP8 h.mean h.mate h.time h.angle

lemma Inputs.slide (h : Inputs k t A T D) :
    (bswing A (bshare A T D) T D).holds (Arc.moving k t Arc.slide).val := by
  rw [slide_eq,holds,band_swing]
  exact Arc.swing_ok h.mean h.mate h.time h.angle

end Hull

namespace Arc
open Rarity.Hull
variable {k t : ℝ}

theorem Zone.screened (h : Zone k t)
    {skip : Hull → Hull → Bool} {test : Hull → Hull → Hull → Hull → Hull → Bool}
    (cert : Band.Clear (Hull.apply (Hull.screen skip test)) broad middle bearing)
    (keep : ∀ {T D : Hull}, T.holds t → D.holds (k*t) → skip T D=false) :
    ∃ A T D, Inputs k t A T D ∧ test A (Hull.bshare A T D) (locationBox A T D) T D=true := by
  by_contra! hn
  apply cert (a:=axis k t) (b:=t) (c:=k*t) _ h.bounds.1 h.bounds.2.1 h.bounds.2.2
  intro A T D ha ht hd
  have ht' := of_get ht
  have hd' := of_get hd
  have hg := (Hull.sub_ok ht' hd').not_above (sub_nonpos.mpr h.ahead)
  change Hull.screen skip test (get A) (get T) (get D)=false
  simp only [Hull.screen,hg,keep ht' hd',Bool.false_or]
  apply Band.not_both
  intro he
  have hh : Inputs k t (get A) (get T) (get D) := ⟨of_get ha,ht',hd',he⟩
  have h₀ := hh.press.not_below h.admissible.offset.le
  have h₁ := (Hull.scale_ok hh.mean hh.mate ht' hd').not_miss h.admissible.mass
  change ((locationBox (get A) (get T) (get D)).below || _ || _)=false
  simp only [h₀,h₁,Bool.false_or]
  exact Bool.eq_false_iff.mpr (hn _ _ _ hh)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
