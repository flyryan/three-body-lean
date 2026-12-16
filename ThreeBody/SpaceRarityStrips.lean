module

public import ThreeBody.SpaceRarityBorder

/-! # Signs on the two overlapping strips -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

open Set

variable {k t : ℝ}

lemma Zone.lifted (h : Zone k t) (hs : k∈Icc (19/2) (21/2))
    (ht : t∈Icc (7/1024) (21/2048)) : 0<(flow k t rock).speed := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.highStrip) (test:=Hull.lifts) cert_gainK (by
    intro T D ht' hd
    rw [Hull.highStrip,Hull.after ht' hd h.pos hs.1,Hull.through ht' hd h.pos hs.2,
      (Hull.mark 2048 14 ht').not_below (by linarith only [ht.1]),
      (Hull.mark 2048 21 ht').not_above (by linarith only [ht.2])]
    rfl)
  simp only [Hull.lifts,Bool.and_eq_true] at hi
  obtain ⟨⟨hp,hm⟩,hh⟩ := hi
  exact (Hull.crossing_ok i.mean i.mate i.press i.time i.angle i.denom hp hm rock).speed.above hh

lemma Zone.falling (h : Zone k t) (hs : k∈Icc (19/2) (21/2))
    (ht : t∈Icc (15/2048) (33/4096)) :
    (flow k t slide).speed<0 ∧ (moving k t rock).speed<0 := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.lowStrip) (test:=Hull.falls) cert_decreases (by
    intro T D ht' hd
    rw [Hull.lowStrip,Hull.after ht' hd h.pos hs.1,Hull.through ht' hd h.pos hs.2,
      (Hull.mark 4096 30 ht').not_below (by linarith only [ht.1]),
      (Hull.mark 4096 33 ht').not_above (by linarith only [ht.2])]
    rfl)
  simp only [Hull.falls,Bool.and_eq_true] at hi
  obtain ⟨⟨⟨hp,hm⟩,hh⟩,hy⟩ := hi
  exact ⟨(Hull.crossing_ok i.mean i.mate i.press i.time i.angle i.denom hp hm slide).speed.below hh,
    (Hull.inspect_ok i.mean i.mate i.press i.time i.angle i.denom hp rock).speed.below hy⟩

/-- A normalized squared reciprocal ratio. It removes a factor common to
all roots at the same k, which can be small near the endpoint k = 1. -/
def weight (k t : ℝ) := axis k t*(1024*t)^4/(mate k t*mate k t)

lemma Zone.before (h : Zone k t) (hk : k≤19/2) (ht : t∈Icc (15/2048) (19/2048))
    (hv : V k t=0) : U k t<0 ∧ weight k t<86 ∧ weight k t<67+500*(k*t) := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.floor) (test:=Hull.belowBoth) cert_before (by
    intro T D ht' hd
    rw [Hull.floor,Hull.before ht' hd h.pos hk,
      (Hull.mark 2048 15 ht').not_below (by linarith only [ht.1]),
      (Hull.mark 2048 19 ht').not_above (by linarith only [ht.2])]
    rfl)
  simp only [Hull.belowBoth,i.slide.not_miss hv,Bool.false_or,Bool.and_eq_true] at hi
  have hw := Hull.times_ok i.mean (Hull.pow_ok (Hull.times_ok (Hull.num 1024) i.time) 4)
  have hn := Hull.times_ok i.mate i.mate
  have hp := mul_pos h.admissible.spread h.admissible.spread
  exact ⟨i.rock.below hi.2,(div_lt_iff₀ hp).mpr (sub_neg.mp
      ((Hull.sub_ok hw (Hull.times_ok (Hull.num 86) hn)).below hi.1.1)),
    (div_lt_iff₀ hp).mpr (sub_neg.mp ((Hull.sub_ok hw (Hull.times_ok
      (Hull.plus_ok (Hull.num 67) (Hull.times_ok (Hull.num 500) i.angle)) hn)).below hi.1.2))⟩

lemma Zone.beyond (h : Zone k t) (hk : k≤19/2) (ht : 19/2048≤t)
    (hu : U k t=0) : 86<weight k t ∨ 67+500*(k*t)<weight k t := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.ceiling) (test:=Hull.aboveOne) cert_beyond (by
    intro T D ht' hd
    rw [Hull.ceiling,Hull.before ht' hd h.pos hk,
      (Hull.mark 2048 19 ht').not_below (by linarith only [ht])]
    rfl)
  simp only [Hull.aboveOne,i.rock.not_miss hu,Bool.false_or,Bool.or_eq_true] at hi
  have hw := Hull.times_ok i.mean (Hull.pow_ok (Hull.times_ok (Hull.num 1024) i.time) 4)
  have hn := Hull.times_ok i.mate i.mate
  have hp := mul_pos h.admissible.spread h.admissible.spread
  rcases hi with h₁|h₂
  · exact .inl ((lt_div_iff₀ hp).mpr (sub_pos.mp
      ((Hull.sub_ok hw (Hull.times_ok (Hull.num 86) hn)).above h₁)))
  exact .inr ((lt_div_iff₀ hp).mpr (sub_pos.mp ((Hull.sub_ok hw (Hull.times_ok
    (Hull.plus_ok (Hull.num 67) (Hull.times_ok (Hull.num 500) i.angle)) hn)).above h₂)))

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
