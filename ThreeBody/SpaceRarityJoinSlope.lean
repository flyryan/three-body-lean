module

public import ThreeBody.SpaceRarityJoinCell
public import ThreeBody.SpaceRarityOptSlopes

/-! # Signs of the two transverse derivatives at the algebraic site -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open Rarity.Opt Rarity.Arc Rarity.Hull Set

variable {r w t d : ℝ}

structure Pin (r w t d : ℝ) : Prop where
  mean : (cell 264605465677574).holds r
  share : (cell 90938759788113).holds w
  time : (cell 256230660483).holds t
  angle : (cell 84025109471666).holds d

lemma Pin.ranges (h : Pin r w t d) :
    r ∈ Icc (94/100:ℝ) 1 ∧ w ∈ Icc (29/100:ℝ) (36/100) ∧ Hot t d := by
  obtain ⟨hr,hw,ht,hd⟩ := h
  rw [inside] at hr hw ht hd
  norm_num at hr hw ht hd
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩ <;> linarith only [hr,hw,ht,hd]

def patch (e : Expr) :=
  (Jet.ball (cell 264605465677574) (cell 90938759788113)
    (cell 256230660483) (cell 84025109471666) e).dy

lemma Pin.contains (h : Pin r w t d) (e : Expr) :
    (patch e).holds (Jet.real r w t d e).dy :=
  (controls h.mean h.mean h.share h.time h.angle h.time h.angle e).dy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
lemma certified : (patch eqn).above = true ∧
    (unitG * patch eqn + 400 * (unitF * patch env)).below = true := by
  decide +kernel

lemma Pin.slopes (h : Pin r w t d) :
    0 < (Jet.real r w t d eqn).dy ∧
    gScale * (Jet.real r w t d eqn).dy +
      400 * (fScale * (Jet.real r w t d env).dy) < 0 := by
  exact ⟨(h.contains eqn).above certified.1,
    (plus_ok (times_ok unitG_ok (h.contains eqn))
      (times_ok (num 400) (times_ok unitF_ok (h.contains env)))).below certified.2⟩

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
