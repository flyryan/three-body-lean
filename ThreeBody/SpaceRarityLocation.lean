module

public import ThreeBody.SpaceRarityCard
public import ThreeBody.SpaceRarityFocus6
public import ThreeBody.SpaceRarityDown1

/-! # At most one moving ratio and two still ones -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Turning Locator
variable {k t r : ℝ}

lemma coordinates (hk : 1<k) (hr : 0<r) (h : Room k r t) (hz : Zone k t) :
    axis k t = meanSq k r t ∧ mate k t = quotient k r t := by
  have he := (point hk hr h).axis_eq hz
  exact ⟨he,by rw [mate,shareAt,he,←share_eq hk hr h]⟩

lemma slide_member (hk : 1<k) (hr : 0<r) (h : Room k r t) (hm : Mobile k r t) :
    zero k slide t := by
  have hz := (special hk hr h (.inr hm)).localize hk focus_bound
  obtain ⟨ha,hn⟩ := coordinates hk hr h hz.toZone
  refine ⟨hz,?_⟩
  rw [slide_eq,ha,hn]
  exact hm.align

lemma rock_member (hk : 1<k) (hr : 0<r) (h : Room k r t)
    (he : Locator.residual k r t=0) : zero k rock t := by
  have hz := (special hk hr h (.inl he)).localize hk focus_bound
  obtain ⟨ha,hn⟩ := coordinates hk hr h hz.toZone
  refine ⟨hz,?_⟩
  rw [rock_eq,ha,hn]
  exact he

theorem rising_count (k : ℝ) : Limits (costs k 19) 1 := by
  apply (slide_count (k:=k) negative).fold le_rfl (fun t => recover k t⁻¹)
  rintro _ ⟨M,rfl,rfl,h⟩
  obtain ⟨hk,t,u,e⟩ := rising h
  exact ⟨t,slide_member hk (offset_pos _) u e,
    (recover_eq hk (offset_pos _) u).trans (ratio_eq _).symm⟩

theorem still_count (k : ℝ) (cert : Band.Clear recovers broad middle bearing) :
    Limits (costs k 20) 2 := by
  apply (rock_count (k:=k) cert).fold le_rfl (fun t => recover k t⁻¹)
  rintro _ ⟨M,rfl,rfl,h⟩
  obtain ⟨hk,t,u,e⟩ := rest h
  exact ⟨t,rock_member hk (offset_pos _) u e,
    (recover_eq hk (offset_pos _) u).trans (ratio_eq _).symm⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
