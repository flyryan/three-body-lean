module

public import ThreeBody.SpaceRarityProjector1

/-! # Exact tests for the two exceptional orders -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator
variable {k t q : ℝ}

lemma Zone.mobile (h : Zone k t) (hv : (moving k t slide).val=0) :
    Mobile k (location k t) t ↔ (moving k t rock).val<0 := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=fun _ _ => false) (test:=Hull.unlock)
    cert_possible (by intros; rfl)
  simp only [Hull.unlock,i.slide.not_miss hv,Bool.false_or,Bool.and_eq_true] at hi
  obtain ⟨⟨h₇,hp⟩,ht⟩ := hi
  have hc := (i.cost_ok h h₇).above hp
  have he : 0<Locator.demand k (location k t) t ↔ (moving k t rock).val<0 := by
    rw [Locator.demand,h.rock_formula,div_pos_iff_of_pos_right hc,neg_pos]
  constructor
  · exact fun hm => he.mp hm.positive
  intro hm
  have ho := i.rock.not_above hm.le
  rw [ho,Bool.false_or] at ht
  exact ⟨h.slide_formula.symm.trans hv,he.mpr hm,
    (show Hull.Ready k t A T D from ⟨i,h,h₇,hp⟩).sufficient ht⟩

lemma still_exact : costs k 20 q ↔ ∃ t, zero k rock t ∧ q=reading k t := by
  refine ⟨still_ratio,?_⟩
  rintro ⟨t,h,rfl⟩
  exact still_cost h

lemma moving_exact :
    costs k 19 q ↔ (∃ t, zero k slide t ∧ (moving k t rock).val<0 ∧ q=reading k t)
      ∧ ¬costs k 20 q := by
  constructor
  · rintro ⟨M,rfl,rfl,h⟩
    obtain ⟨hk,t,ht,hm⟩ := rising h
    have hv := slide_member hk (offset_pos _) ht hm
    have hz := hv.1.toZone
    have hr := (ratio_eq _).trans (recover_eq hk (offset_pos _) ht).symm |>.trans
      (recover_eq hk hz.pressure.1 hz.room)
    have hq := hz.offset_eq hr
    rw [hq] at hm
    refine ⟨⟨t,hv,(hz.mobile hv.2).mp hm,hr⟩,?_⟩
    intro h₂
    exact (by decide : (19:ℕ)≠20) (unique_order h ((member_iff (M:=M) rfl 20).mp h₂))
  rintro ⟨⟨t,ht,hs,rfl⟩,hx⟩
  have hz := ht.1.toZone
  obtain ⟨M,hk,hr⟩ := provide hz.curve (show 1≤reading k t by linarith only [hz.heavy])
  have hn : ¬Suffices M 18 := by
    obtain ⟨ha,hb⟩ := heaviest_first M
    rw [←reorder M 18,first_mass ha hb (by decide) (by decide),not_not,moving_iff,
      hk,hz.offset_eq hr]
    exact ⟨hz.curve,t,hz.room,.inr ((hz.mobile ht.2).mpr hs)⟩
  have hy : Suffices M 19 := by
    by_contra hall
    exact hx ⟨M,hk,hr,fun _ => ⟨fun p => lt_of_not_ge (fun l => hall (p.raise l)),
      suffices_of_twenty M⟩⟩
  exact ⟨M,hk,hr,fun _ => ⟨fun p => lt_of_not_ge (fun l => hn (p.raise l)),hy.raise⟩⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
