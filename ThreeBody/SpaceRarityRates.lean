module

public import ThreeBody.SpaceRarityTrack

/-! # The first derivative is the specified rational vector -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Filter
open scoped Topology
variable {k t : ℝ} {x : Triple ℝ}

lemma Rates.system (j : Rates k t x) (h : Interior k t) :
    System (axis k t) (mate k t) (location k t) t (k*t) x
      (force (axis k t) (mate k t) (location k t) t (k*t)) := by
  have ht := Dot.arg h.pos
  have hd := ht.scale k
  constructor
  · have he := (h.den_dot.times j.dn).same
      ((((hd.scale 525).offset 125).times j.da).minus (hd.scale 225) |>.plus (Dot.const t 75))
      h.pos (h.nearby.mono (fun _ hu => hu.linear))
    simp only [force]
    linear_combination he
  · have hn := ht.times j.dn
    have h₀ := (Dot.const t 1).minus ((j.da.plus hn).scale 36)
    have h₁ := (ht.scale 10).times (((j.da.scale 15).plus (hn.scale 5)).offset 3)
    have he := j.dr.same (h₀.plus h₁) h.pos (.of_forall (fun _ => rfl))
    simp only [force,c₀,c₁]
    linear_combination he
  have he := (h.factor_dot.times j.da).same (((j.dn.times j.dr).square).scale 25)
    h.pos (h.nearby.mono (fun _ hu => hu.balance))
  have hp := h.admissible.spread
  have hr := h.admissible.offset
  apply mul_left_cancel₀ (show 25*mate k t*location k t≠0 by
    have : 0<location k t := hr
    positivity)
  simp only [force]
  linear_combination axis k t*he - (x.u+4*axis k t)*h.balance

lemma Rates.eq (j : Rates k t x) (h : Interior k t) : x=velocity k t :=
  (j.system h).answer h.toZone h.admissible.mean h.admissible.spread h.admissible.offset

lemma Interior.first (h : Interior k t) : Rates k t (velocity k t) := by
  obtain ⟨x,j⟩ := h.rates
  rw [←j.eq h]
  exact j

lemma Interior.velocity_system (h : Interior k t) :
    System (axis k t) (mate k t) (location k t) t (k*t) (velocity k t)
      (force (axis k t) (mate k t) (location k t) t (k*t)) := h.first.system h

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
