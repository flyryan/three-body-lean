module

public import ThreeBody.SpaceFlyoutSpeeds

/-! # Uniform collision windows and escape for the full speed family -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
namespace ThreeSpeeds

lemma margin (A : MaximalFlight system points (speeds k) D f) (hk : 2/3 ≤ k) :
    ∃ v, 9/10*k < v ∧
      Tail system (system.energyOf points (speeds k)) (201/200) D f 0 v := by
  obtain ⟨v,hv,i⟩ := (opened A hk).departure (Ejection.journey A) A.flight.origin
  refine ⟨v,?_,i⟩
  rw [Ejection.reserve,clearance,(read A).2.1,(read A).2.2] at hv
  norm_num [Detection.gravity,system,Masses.total] at hv
  apply lt_of_not_ge
  intro ha
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) hk 2
  have hi := pow_le_pow_left₀ i.pace.le ha 2
  linarith only [hh,hv,hi]

/-- The launch condition and all later readings have a strictly positive margin. -/
theorem permanent (A : MaximalFlight system points (speeds k) D f)
    (hk : 2/3 ≤ k) (ht : 0 ≤ t) :
    t ∈ D ∧ innerRadius (f t) < 201/200 ∧
    24 + 9/10*k*t ≤ rho system f t ∧
    4599/200 + 9/10*k*t ≤ separation (f t) ∧
    Signal system (system.energyOf points (speeds k)) f t := by
  obtain ⟨v,hv,i⟩ := margin A hk
  have hb := i.grows t ht
  rw [(read A).2.1,sub_zero] at hb
  have hk' : 0 < 9/10*k := by linarith only [hk]
  have hr := (add_le_add_right (mul_le_mul_of_nonneg_right hv.le ht) 24).trans hb
  have hj := (le_add_of_nonneg_right (mul_nonneg hk'.le ht)).trans hr
  refine ⟨i.future ht,i.short _ ht,hr,?_,
    enough i.pace i.extra (i.speed _ ht) (i.short _ ht).le ?_ ?_ ?_⟩
  · have hh : rho system f t - 201/200 ≤ separation (f t) := below _ (i.short _ ht).le
    linarith only [hr,hh]
  · exact lt_of_lt_of_le (by norm_num) hj
  · apply lt_of_lt_of_le _ hj
    rw [div_lt_iff₀ (sq_pos_of_pos i.pace)]
    norm_num [Detection.gravity,system,Masses.total]
    have h : 3/5 < v := by linarith only [hv,hk]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) h.le 2]
  apply lt_of_lt_of_le _ hj
  rw [div_lt_iff₀ (sub_pos.mpr i.extra)]
  have ha := i.room
  unfold binding at ha
  change 2*system.energyOf points (speeds k) + 2*(2303/7485*1*1)/(201/200) <
    outerMass system*v^2 at ha
  have hw : Ejection.weight system = 2303/2495 := by norm_num [Ejection.weight,system]
  rw [hw]
  linarith only [ha]

/-- Each open interval of length 15/4 contains a BC collision. -/
theorem repeated (A : MaximalFlight system points (speeds k) D f)
    (hk : 2/3 ≤ k) (hs : 0 ≤ s) : ∃ u ∈ Ioo s (s+15/4), (f u).2.1 = (f u).2.2 := by
  apply Ejection.Line.hit (d:=22) (B:=201/200) (k:=3/5) A (aligned k).1 (aligned k).2
    (lt_add_of_pos_right s (by norm_num)) (permanent A hk hs).1
    (permanent A hk (by linarith only [hs] : 0 ≤ s+15/4)).1 (by norm_num)
  · intro u hu
    have ht := hs.trans hu.1
    refine le_trans ?_ (permanent A hk ht).2.2.2.1
    exact le_trans (by norm_num : (22:ℝ) ≤ 4599/200) (le_add_of_nonneg_right
      (mul_nonneg (by linarith only [hk]) ht))
  · exact fun _ hu => (permanent A hk (hs.trans hu.1)).2.1.le
  · norm_num [gm,Detection.attraction,system]
  rw [add_sub_cancel_left]
  norm_num

end ThreeSpeeds

end BoundedPair
end Tidal

end ThreeBody.Space
