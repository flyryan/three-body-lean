module

public import ThreeBody.SpaceRarityOptPoint

/-! # A strict lower witness and the unique extremal mass parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}

variable {m : ℝ}

lemma checked.start (h : checked r w t d m) (hr : 0≤r)
    (hw : w∈Icc (29/100:ℝ) (36/100)) (hl : Hot t d) :
    0<firstForm r t d ∧ ∀ z : ℝ, 29/100≤z → z≤36/100 → 0≤secondForm r z t d := by
  unfold checked Checks at h
  obtain ⟨he,ha,hb,_⟩ := h
  rw [Jet.val_real,eqn_value] at he
  rw [Jet.val_real,env_value,Jet.val_real] at ha hb
  refine ⟨he,?_⟩
  intro z hz hu
  refine le_trans ?_ (change_lower (w:=w) (z:=z) hl hr (by linarith only [hw.1])
    (by linarith only [hz]))
  have h₁ := mul_nonneg ha.le (show 0≤1+(z-w) by linarith only [hz,hw.2])
  have h₂ := mul_nonneg hb.le (show 0≤1-(z-w) by linarith only [hu,hw.1])
  linarith only [h₁,h₂]

lemma checked.lower (h : checked r w t d m) (hr : r∈Icc (94/100:ℝ) 1)
    (hw : w∈Icc (29/100:ℝ) (36/100)) (hl : Hot t d) (b : Best k) : r<summit k := by
  obtain ⟨he,hs⟩ := h.start (by linarith only [hr.1]) hw hl
  obtain ⟨s,h₁,h₂⟩ := improve hl hr he (keep hr hl hs)
  exact h₁.trans_le (h₂.limit b)

lemma Point.lower (b : Best k) : (Point.R:ℝ)<summit k := by
  obtain ⟨hr,hs,hl,hw,_⟩ := Point.ranges
  exact Point.support.lower ⟨by linarith only [hr],hs⟩ hw hl b

lemma best_site (b : Best k) : ∃ t, Site (summit k) t (k*t) := by
  obtain ⟨t,h⟩ := (peak b.curve).mem
  exact ⟨t,at_room b.curve (Point.ranges.1.trans (Point.lower b).le) h⟩

end Opt

namespace Arc

theorem Best.unique {k l : ℝ} (b : Best k) (c : Best l) : k=l :=
  Opt.only_split b c (Opt.Point.ranges.1.trans (Opt.Point.lower b).le)

theorem unique_best : ∃! k, Best k := by
  obtain ⟨k,b⟩ := best
  exact ⟨k,b,fun _ h => h.unique b⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
