module

public import ThreeBody.SpaceRarityCheck

/-! # Derivative sign tests for counting exceptional values -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

def middle : Band := ⟨1099511627776,3985729650688⟩
def bearing : Band := ⟨1099511627776,30786325577728⟩

def declines := Hull.apply (Hull.clear slide Hull.low)
def recovers := Hull.apply (Hull.clear rock Hull.high)

variable {k t : ℝ}

lemma Zone.probe (h : Zone k t) {e : Expr} {test : Row Hull → Bool}
    (cert : Band.Clear (Hull.apply (Hull.clear e test)) broad middle bearing) :
    ∃ X, Hull.Covers X (moving k t e) ∧ test X=true := by
  by_contra! hn
  apply cert (a:=axis k t) (b:=t) (c:=k*t)
  · intro A T D ha ht hd
    apply Hull.fails h e test _ (Hull.of_get ha) (Hull.of_get ht) (Hull.of_get hd)
    intro X hx
    exact Bool.eq_false_iff.mpr (hn X hx)
  · norm_num [broad,Band.contains,Band.unit]
    constructor <;> linarith only [h.admissible.mean,h.admissible.wide]
  · norm_num [middle,Band.contains,Band.unit]
    constructor <;> linarith only [h.lower,h.upper]
  norm_num [bearing,Band.contains,Band.unit]
  constructor <;> linarith only [h.lower,h.ahead,h.tilt]

lemma Zone.down (h : Zone k t) (cert : Band.Clear declines broad middle bearing)
    (hx : (moving k t slide).val=0) : (moving k t slide).speed<0 := by
  obtain ⟨x,hc,ho⟩ := h.probe (e:=slide) (test:=Hull.low) cert
  apply hc.speed.below
  simpa only [Hull.low,hc.val.not_miss hx,Bool.false_or] using ho

lemma Zone.up (h : Zone k t) (cert : Band.Clear recovers broad middle bearing)
    (hx : (moving k t rock).speed=0) : 0<(moving k t rock).change := by
  obtain ⟨x,hc,ho⟩ := h.probe (e:=rock) (test:=Hull.high) cert
  apply hc.change.above
  simpa only [Hull.high,hc.speed.not_miss hx,Bool.false_or] using ho

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
