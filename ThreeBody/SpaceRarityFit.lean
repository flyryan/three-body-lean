module

public import ThreeBody.SpaceRarityTransport

/-! # Equivalence with feasibility in the two velocity constraints -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}

/-- The two velocity constraints in chart coordinates. -/
def Fit (a n t d : ℝ) : Prop :=
  0≤Narrow.P3 a n t d ∧
  (1+press a n t/11)^2*(d-t)^2*a*t*n ≤ (Narrow.P3 a n t d/7082460)^2

lemma Strip.inverse (h : Strip k t) (g : Point a n t (k*t)) :
    meanSq k (press a n t) t=a ∧ quotient k (press a n t) t=n := by
  have hd := h.determinant.ne'
  have he := (eq_div_iff h.denom.ne').mp g.equation
  unfold den at he
  unfold meanSq quotient
  rw [div_eq_iff hd,div_eq_iff hd]
  unfold Locator.large Locator.small Locator.det press
  constructor
  · linear_combination t*(36-50*t)*he
  linear_combination (150*t-36)*he

lemma Strip.thin (h : Strip k t) (hn : 0<n) (hr : 0<press a n t) : a+t*n<1/36 := by
  have hu : 0<36-150*t := by linarith only [h.top]
  unfold press at hr
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [hr,h.pos,mul_pos h.pos (mul_pos h.pos hn)]

lemma Strip.room (h : Strip k t) (g : Point a n t (k*t)) (hf : Fit a n t (k*t)) :
    Room k (press a n t) t := by
  obtain ⟨ha,hn⟩ := h.inverse g
  refine ⟨h.pos,h.early,ha.symm ▸ g.mean,hn.symm ▸ g.spread,?_,?_,?_,?_⟩
  · rw [square,ha,hn]
    exact h.thin g.spread g.offset
  · rw [scaleError,ha,hn]
    exact g.mass
  · rw [pace,ha,hn]
    exact div_nonneg hf.1 (by norm_num)
  rw [loadSq,pace,ha,hn]
  exact hf.2

lemma fit_of_room (hk : 1<k) (h : Room k r t) :
    Fit (meanSq k r t) (quotient k r t) t (k*t) := by
  unfold Fit
  rw [press_eq hk h]
  refine ⟨?_,h.capacity⟩
  have hu := (le_div_iff₀ (show (0:ℝ)<7082460 by norm_num)).mp h.motion
  simpa only [zero_mul] using hu

lemma Strip.room_iff (h : Strip k t) (hr : 0<r) :
    Room k r t ↔ Domain k t ∧ pressureAt k t=r ∧ Fit (track k t) (gapRate k t) t (k*t) := by
  constructor
  · intro j
    have g := Arc.point h.curve hr j
    have v := h.domain g.root
    have hl := (v.pressure_eq g).trans (press_eq h.curve j)
    refine ⟨v,hl,?_⟩
    have hi := h.inverse v.admissible
    change meanSq k (pressureAt k t) t=_ ∧ quotient k (pressureAt k t) t=_ at hi
    rw [hl] at hi
    rw [←hi.1,←hi.2]
    exact fit_of_room h.curve j
  rintro ⟨g,rfl,hf⟩
  exact h.room g.admissible hf

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
