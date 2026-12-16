module

public import ThreeBody.SpaceRarityPace

/-! # Every stationary root gives an actual obstruction -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator
variable {k t : ℝ}

/-- Every point in the zone passes *all* kinematic constraints. The
derivative counting argument did not require this converse. -/
theorem Zone.room (h : Zone k t) : Room k (location k t) t := by
  have j := Hull.Inputs.coarse h
  have hv := j.pace h
  have hl := j.load h
  have hc := Hull.sub_ok (Hull.pow_ok hv 2) hl
  refine ⟨h.pos,by linarith only [h.top],?_,?_,?_,?_,?_,?_⟩
  · rw [h.inverse.1]
    exact h.admissible.mean
  · rw [h.inverse.2]
    exact h.admissible.spread
  · rw [square,h.inverse.1,h.inverse.2]
    exact h.thin
  · rw [scaleError,h.inverse.1,h.inverse.2]
    exact h.admissible.mass
  · exact (hv.above (by decide +kernel)).le
  exact (sub_pos.mp (hc.above (by decide +kernel))).le

def reading (k t : ℝ) := 11/location k t

lemma Zone.heavy (h : Zone k t) : 11<reading k t := by
  exact (lt_div_iff₀ h.pressure.1).mpr (by linarith only [h.pressure.2])

lemma Zone.rock_formula (h : Zone k t) :
    (moving k t rock).val=Locator.residual k (location k t) t := by
  rw [rock_eq,Locator.residual,h.inverse.1,h.inverse.2]

lemma Zone.slide_formula (h : Zone k t) :
    (moving k t slide).val=Locator.minor k (location k t) t := by
  rw [slide_eq]
  simp only [Locator.minor,h.inverse.1,h.inverse.2,swing]

lemma Zone.offset_eq (h : Zone k t) {M : Masses} (hr : ratio M=reading k t) :
    offset M=location k t := by
  rw [ratio_eq,reading,(div_eq_div_iff (offset_pos M).ne' h.pressure.1.ne')] at hr
  linarith only [hr]

theorem Zone.twenty (h : Zone k t) {M : Masses} (hk : curvature (heaviest M)=k)
    (hr : ratio (heaviest M)=reading k t) (he : (moving k t rock).val=0) :
    price M 20 := by
  obtain ⟨ha,hb⟩ := heaviest_first M
  have hm : ¬Suffices M 19 := by
    rw [←reorder M 19,first_mass ha hb (by decide) (by decide),not_not,last_iff,
      hk,h.offset_eq hr]
    exact ⟨h.curve,t,h.room,h.rock_formula.symm.trans he⟩
  exact fun _ => ⟨fun p => lt_of_not_ge (fun l => hm (p.raise l)),suffices_of_twenty M⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
