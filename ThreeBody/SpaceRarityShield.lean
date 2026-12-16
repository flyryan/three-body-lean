module

public import ThreeBody.SpaceRarityAperture
public import ThreeBody.SpaceRarityScreen

/-! # Dyadic inclusion on the full chart -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

structure Cell (a n t d : ℝ) (A T D : Hull) : Prop where
  mean : A.holds a
  time : T.holds t
  angle : D.holds d
  denom : (bden T D).above=true
  share : (bshare A T D).holds n

variable {a n t d : ℝ} {A T D : Hull}

lemma Cell.press (h : Cell a n t d A T D) :
    (locationBox A T D).holds (Arc.press a n t) := press_ok h.mean h.share h.time

end Hull

namespace Arc
open Rarity.Hull

def tickBox : Band := ⟨0,9382499223689⟩

structure Full (a n t d : ℝ) : Prop extends Point a n t d where
  time : 0<t
  top : t≤1/30
  angle : t≤d
  tilt : d≤3/8

variable {a n t d k : ℝ}

lemma Strip.full (h : Strip k t) (g : Point a n t (k*t)) : Full a n t (k*t) :=
  ⟨g,h.pos,h.top,h.ahead,by linarith only [h.tilt]⟩

lemma Domain.full (h : Domain k t) : Full (track k t) (gapRate k t) t (k*t) :=
  h.toStrip.full h.admissible

lemma Full.bounds (h : Full a n t d) :
    broad.contains a ∧ tickBox.contains t ∧ angular.contains d := by
  norm_num [broad,tickBox,angular,Band.contains,Band.unit]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;>
    linarith only [h.mean,h.wide,h.time,h.top,h.angle,h.tilt]

lemma Full.screen (h : Full a n t d)
    {skip : Hull → Hull → Bool} {test : Hull → Hull → Hull → Hull → Hull → Bool}
    (cert : Band.Clear (Hull.apply (Hull.screen skip test)) broad tickBox angular)
    (keep : ∀ {T D : Hull}, T.holds t → D.holds d → skip T D=false) :
    ∃ A T D, Cell a n t d A T D ∧ test A (Hull.bshare A T D) (locationBox A T D) T D=true := by
  by_contra! hn
  apply cert (a:=a) (b:=t) (c:=d) _ h.bounds.1 h.bounds.2.1 h.bounds.2.2
  intro A T D ha ht hd
  have ht' := of_get ht
  have hd' := of_get hd
  have hg := (Hull.sub_ok ht' hd').not_above (sub_nonpos.mpr h.angle)
  change Hull.screen skip test (get A) (get T) (get D)=false
  simp only [Hull.screen,hg,keep ht' hd',Bool.false_or]
  apply Band.not_both
  intro he
  have hh : Cell a n t d (get A) (get T) (get D) :=
    ⟨of_get ha,ht',hd',he,h.equation.symm ▸ Hull.share_ok (of_get ha) ht' hd' he⟩
  have h₀ := hh.press.not_below h.offset.le
  have h₁ := (Hull.scale_ok hh.mean hh.share ht' hd').not_miss h.mass
  change ((locationBox (get A) (get T) (get D)).below || _ || _)=false
  simp only [h₀,h₁,Bool.false_or]
  exact Bool.eq_false_iff.mpr (hn _ _ _ hh)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
