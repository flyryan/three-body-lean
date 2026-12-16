module

public import ThreeBody.SpaceRarityRatio
public import ThreeBody.SpaceFlyoutCoulombImpactKnownNarrow

/-! # A bounded chart for all mass ratios needing more than eighteen coefficients -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Narrow

/-- The range in which all further coincidences will be confined. -/
structure Zone (k t : ℝ) : Prop where
  curve : 1<k
  lower : 1/256≤t
  upper : t≤29/2048
  tilt : k*t≤7/64

def den (t d : ℝ) := 63+(375-525*d)*t

def share (a t d : ℝ) := ((525*d-125)*a-225*d+75)/den t d

def press (a n t : ℝ) := 1-36*(a+t*n)+10*t*(15*a+5*(t*n)-3)

def scale (a n t d : ℝ) := 278784*a*t*(4*d-3*t)^3 - 25*(n*press a n t)^2

def swing (a n t d : ℝ) := P4 a n t*P7 a n t d-P5 a n t*P6 a n t d

def cost (a n t d : ℝ) :=
  let l := P6 a n t d
  let h := P7 a n t d
  P9 a n t*h*h-P10 a n t*h*l+P11 a n t*l*l

structure Point (a n t d : ℝ) : Prop where
  mean : 0<a
  wide : a<1/32
  spread : 0<n
  equation : n=share a t d
  offset : 0<press a n t
  mass : scale a n t d=0

structure Special (a n t d : ℝ) : Prop extends Point a n t d where
  early : 0<t
  before : t≤1/30
  angle : t≤d
  bound : d≤3/8
  speed : 0≤P3 a n t d
  test : P8 a n t d=0 ∨ (swing a n t d=0 ∧ cost a n t d*P8 a n t d≤0)

variable {k t a n d r : ℝ}

lemma in_box (hk : 1<k) (hr : 0<r) (h : Room k r t) :
    t≤1/30 ∧ t≤k*t ∧ k*t≤3/8 := by
  have hp := zero_lt_one.trans hk
  have hs := pressure_bound hp h
  have hb : t≤1/30 := by linarith only [hr,hs]
  exact ⟨hb,le_mul_of_one_le_left h.time.le hk.le,(angle_le h.time hb hr (spread_pos hp h)).le⟩

lemma den_pos (ht : 0<t) (hd : d≤3/8) : 0<den t d := by
  have : 0<375-525*d := by linarith only [hd]
  unfold den
  positivity

lemma press_eq (hk : 1<k) (h : Room k r t) :
    press (meanSq k r t) (quotient k r t) t = r := by
  have hp := (Locator.parts (r:=r) (Locator.det_pos h.time h.early (zero_lt_one.trans hk)).ne').1
  rw [square] at hp
  unfold Frame.pressure at hp
  unfold press
  linear_combination hp

lemma share_eq (hk : 1<k) (hr : 0<r) (h : Room k r t) :
    quotient k r t=share (meanSq k r t) t (k*t) := by
  have hp := (Locator.parts (r:=r) (Locator.det_pos h.time h.early (zero_lt_one.trans hk)).ne').2
  rw [square] at hp
  unfold Frame.balance at hp
  apply (eq_div_iff (den_pos h.time (in_box hk hr h).2.2).ne').mpr
  apply mul_left_cancel₀ h.time.ne'
  unfold den
  linear_combination -hp

lemma point (hk : 1<k) (hr : 0<r) (h : Room k r t) :
    Point (meanSq k r t) (quotient k r t) t (k*t) := by
  have he := press_eq hk h
  refine ⟨h.center,?_,h.spread,share_eq hk hr h,he.symm ▸ hr,?_⟩
  · have hn := h.narrow
    rw [square] at hn
    linarith only [hn,mul_pos h.time h.spread]
  rw [scale,he]
  exact h.equation

lemma last_pos (hk : 1<k) (hr : 0<r) (h : Room k r t) :
    P7 (meanSq k r t) (quotient k r t) t (k*t)≠0 := by
  obtain ⟨_,hd,hb⟩ := in_box hk hr h
  have ht := h.time
  have hq := h.spread
  have ha := h.center
  have hn := h.narrow
  rw [square] at hn
  unfold P7
  apply ne_of_gt
  nlinarith only [mul_nonneg (show 0≤k*t by linarith only [ht,hd]) ha.le,hn,ha,
    mul_pos ht hq,mul_le_mul_of_nonneg_right hb (mul_pos ht hq).le]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
