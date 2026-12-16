module

public import ThreeBody.SpaceRarityInner1

/-! # Limits on exceptional parameters from the velocity constraints -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}
open Rarity.Hull
variable {d : ℝ}

lemma Full.maximum (h : Full a n t d) (hs : 0≤Narrow.P3 a n t d) : d<13/40 := by
  by_contra! hu
  obtain ⟨_,_,_,hc,hf⟩ := h.screen cert_outer fun _ hd =>
    (edge hd).not_below (by linarith only [hu])
  exact hs.not_gt ((p3_ok hc.mean hc.share hc.time hc.angle).below hf)

lemma strip_of_room (hk : 1<k) (hr : 0<r) (g : Room k r t) : Strip k t := by
  obtain ⟨hu,hl,hb⟩ := in_box hk hr g
  have h : Full _ _ _ _ := ⟨point hk hr g,g.time,hu,hl,hb⟩
  exact ⟨hk,g.time,hu,(h.maximum (fit_of_room hk g).1).le⟩

lemma Full.velocity_slack (h : Full a n t d) (hd : d≤1/4) :
    0<Narrow.P3 a n t d ∧
    (1+press a n t/11)^2*(d-t)^2*a*t*n < (Narrow.P3 a n t d/7082460)^2 := by
  obtain ⟨_,_,_,hc,hf⟩ := h.screen cert_lower fun _ hv =>
    (quarter hv).not_above (by linarith only [hd])
  exact hc.slack hf

lemma Strip.low (h : Strip k t) (g : Point a n t (k*t)) (hd : k*t≤1/4) :
    Room k (press a n t) t := by
  have h₁ := (h.full g).velocity_slack hd
  exact h.room g ⟨h₁.1.le,h₁.2.le⟩

lemma Strip.secondary (h : Strip k t) (g : Point a n t (k*t))
    (hd : 1/4≤k*t) (hk : k≤11) : 9<k ∧ press a n t<1/6 := by
  obtain ⟨_,_,_,hc,hf⟩ := (h.full g).screen cert_nearEdge (by
    intro T D ht hu
    have hf := (quarter hu).not_below (by linarith only [hd])
    have hg := (edge hu).not_above (by linarith only [h.tilt])
    have hj := (eleven ht hu).not_above
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hk h.pos.le))
    simp only [nearEdge,hf,hg,hj,Bool.false_or])
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hf
  have hq := (sub_ok hc.angle (times_ok (num 9) hc.time)).above h₁
  have hm := (sub_ok (times_ok (num 6) hc.press) first).below h₂
  exact ⟨lt_of_mul_lt_mul_right (sub_pos.mp hq) h.pos.le,by linarith only [hm]⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
