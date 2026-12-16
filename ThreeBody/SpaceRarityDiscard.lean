module

public import ThreeBody.SpaceRarityBoundsBox

/-! # A sufficient test to localize every exceptional contact -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Narrow

def discard (a t d : Band) : Bool :=
  let n := bshare a t d
  inside t d || ((bden t d).above &&
    (n.below || (bpress a n t).below || (bscale a n t d).misses ||
     (bP3 a n t d).below ||
     ((bP8 a n t d).misses && ((bswing a n t d).misses ||
        (bcost a n t d*bP8 a n t d).above))))

lemma Special.survives {a n t k : ℝ} (h : Special a n t (k*t)) (hk : 1<k)
    (hz : ¬Interior k t) : Band.Survives discard a t (k*t) := by
  intro A T D ha ht hd
  have h₀ : inside T D=false := Bool.eq_false_iff.mpr (fun hv => hz (inside_ok ht hd hk hv))
  simp only [discard,h₀,Bool.false_or]
  apply Band.not_both
  intro he
  have hn : (bshare A T D).contains n := h.equation.symm ▸
    share_ok ha ht hd (of_decide_eq_true he)
  have hp := press_ok ha hn ht
  have hi := scale_ok ha hn ht hd
  have hc := nearP3 ha hn ht hd
  have hh := nearP8 ha hn ht hd
  simp only [Band.not_below hn h.spread.le,Band.not_below hp h.offset.le,
    Band.not_miss hi h.mass,Band.not_below hc h.speed,Bool.false_or]
  rcases h.test with hs|⟨hs,hy⟩
  · rw [Band.not_miss hh hs]
    rfl
  rw [Band.not_miss (swing_ok ha hn ht hd) hs,
    Band.not_above (Band.mul (cost_ok ha hn ht hd) hh) hy]
  simp

def broad : Band := ⟨0,8796093022208⟩
def earlyBox : Band := ⟨0,17592186044416⟩
def angular : Band := ⟨0,105553116266496⟩

lemma Special.localize {a n t k : ℝ} (h : Special a n t (k*t)) (hk : 1<k)
    (he : Band.Clear discard broad earlyBox angular) : Interior k t := by
  by_contra hn
  apply he (h.survives hk hn)
  · norm_num [broad,Band.contains,Band.unit]
    constructor <;> linarith only [h.mean,h.wide]
  · norm_num [earlyBox,Band.contains,Band.unit]
    constructor <;> linarith only [h.early,h.before]
  norm_num [angular,Band.contains,Band.unit]
  constructor <;> linarith only [h.angle,h.bound,h.early]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
