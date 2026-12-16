module

public import ThreeBody.SpaceRarityLag

/-! # Validation of the speed and Gram inequalities -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

variable {A T D : Hull} {k t : ℝ}

structure Ready (k t : ℝ) (A T D : Hull) : Prop extends Inputs k t A T D where
  zone : Zone k t
  h₇ : (bP7 A (bshare A T D) T D).above=true
  hp : (cost A (bshare A T D) T D).above=true

namespace Ready

lemma strain_ok (h : Ready k t A T D) :
    (strain (locationBox A T D) T D).holds (Locator.strain k (location k t) t) :=
  times_ok (plus_ok first (div_ok h.press (num 11) (by decide +kernel))) (sub_ok h.angle h.time)

lemma diff_ok (h : Ready k t A T D) :
    (T*bshare A T D).holds (Locator.diffSq k (location k t) t) := by
  rw [Locator.square,h.zone.inverse.2]
  exact times_ok h.time h.mate

lemma n_ok (h : Ready k t A T D) :
    (bshare A T D).holds (Locator.quotient k (location k t) t) := by
  rw [h.zone.inverse.2]
  exact h.mate

lemma a_ok (h : Ready k t A T D) :
    A.holds (Locator.meanSq k (location k t) t) := by
  rw [h.zone.inverse.1]
  exact h.mean

lemma slack_ok (h : Ready k t A T D) :
    (slack A (bshare A T D) T D).holds
      (Locator.slack k (location k t) t (Locator.demand k (location k t) t)) :=
  sub_ok (h.pace h.zone) (times_ok (times_ok h.n_ok (h.amount_ok h.zone h.h₇ h.hp))
    (plus_ok (div_ok (num 3) (num 2) (by decide +kernel))
      (div_ok (times_ok (num 2) (pow_ok (h.pitch_ok h.zone h.h₇) 2))
        (num 5) (by decide +kernel))))

lemma even_ok (h : Ready k t A T D) :
    (even A (bshare A T D) (locationBox A T D) T D).holds
      (Locator.gramEven k (location k t) t (Locator.demand k (location k t) t)) := by
  have hm := h.pitch_ok h.zone h.h₇
  have hh := div_ok (num 3) (num 2) (by decide +kernel)
  exact sub_ok (plus_ok (times_ok (sub_ok (sub_ok first h.a_ok) h.diff_ok) h.slack_ok)
    (times_ok (times_ok (times_ok (num 2) h.strain_ok) h.a_ok) h.diff_ok))
    (times_ok (times_ok h.n_ok (h.amount_ok h.zone h.h₇ h.hp))
      (plus_ok (times_ok (pow_ok (plus_ok hh hm) 2) h.a_ok)
        (times_ok (pow_ok (sub_ok hh hm) 2) h.diff_ok)))

lemma odd_ok (h : Ready k t A T D) :
    (odd A (bshare A T D) (locationBox A T D) T D).holds
      (Locator.gramOdd k (location k t) t (Locator.demand k (location k t) t)) :=
  plus_ok (plus_ok (times_ok (sub_ok (sub_ok first h.a_ok) h.diff_ok) h.strain_ok)
    (times_ok (num 2) h.slack_ok))
    (times_ok (times_ok (times_ok (num 2) h.n_ok) (h.amount_ok h.zone h.h₇ h.hp))
      (sub_ok (div_ok (num 9) (num 4) (by decide +kernel)) (pow_ok (h.pitch_ok h.zone h.h₇) 2)))

lemma sufficient (h : Ready k t A T D)
    (he : enough A (bshare A T D) (locationBox A T D) T D=true) :
    Locator.Values k (location k t) t (Locator.demand k (location k t) t) := by
  simp only [enough,Bool.and_eq_true] at he
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := he
  exact ⟨(h.slack_ok.above h₁).le,
    (sub_pos.mp ((sub_ok (pow_ok h.slack_ok 2) (h.load h.zone)).above h₂)).le,
    (h.even_ok.above h₃).le,
    (sub_pos.mp ((sub_ok (pow_ok h.even_ok 2)
      (times_ok (times_ok h.a_ok h.diff_ok) (pow_ok h.odd_ok 2))).above h₄)).le⟩

end Ready
end Hull

namespace Arc

def projectionTest := Hull.apply (Hull.screen (fun _ _ => false) Hull.unlock)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
