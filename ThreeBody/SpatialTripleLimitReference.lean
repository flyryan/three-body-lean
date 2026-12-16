module

public import ThreeBody.SpatialTripleLimitRadius

/-! # The shrinking equilateral solution and its range of scales -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

open Sundman.RadialSeries
open Horizon.PositiveTime (firstTime position strength)

namespace Range
variable (h : Range G)

lemma physical (ht : t<date G) :
    Physical (masses G h.pos) ((masses G h.pos).energyOf here (speed 1 0)) (fall G) t ∧
      Sundman.ordinary (fall G t) := by
  have he := sign h.pos h.high (a:=1) (b:=0) (by norm_num)
  have ha := Horizon.PositiveTime.laws he ordinary (aligned h.pos) ht
  have hb := Horizon.PositiveTime.position_ordinary he ordinary ht
  have hw : position (masses G h.pos) here (speed 1 0) (date G)=fall G := by
    funext u
    rw [position,center,balance,smul_zero,add_zero,shiftBy,show diag (0:E)=0 by rfl,
      add_zero,placed,energy _ (by norm_num),strength,gravity,size]
    rfl
  rw [hw] at ha hb
  exact ⟨ha,hb⟩

include h

lemma start_radius : radius G 0=1 := by
  have he := sign h.pos h.high (a:=1) (b:=0) (by norm_num)
  have hd : (masses G h.pos).relative here (speed 1 0)<0 := by rw [rate];norm_num
  have hh := Horizon.PositiveTime.first_integral ordinary he hd (aligned h.pos)
  rw [when,energy _ (by norm_num),strength,gravity,size] at hh
  change date G=flightTime (9-G/√2) (potential G) (√18) at hh
  rw [radius,radiusIn,sub_zero,hh,distance_eq h.nonnegative h.strong (by positivity),
    div_self (by positivity)]

lemma start_speed : closing G 0=1 := by
  have hh := h.start_radius
  rw [radius,div_eq_iff (by positivity),one_mul] at hh
  rw [closing,speedIn,neg_neg,hh,escapeSpeed,potential,
    mul_div_cancel_right₀ _ (by positivity),sub_add_cancel,show (2:ℝ)*9=18 by norm_num,
    div_self (by positivity)]

lemma start_point : fall G 0=here ∧ deriv (fall G) 0=speed 1 0 := by
  constructor
  · rw [fall,h.start_radius,one_smul]
  rw [show deriv (fall G) 0 = (-closing G 0) • here from
    ((h.falling h.time).smul_const here).deriv,h.start_speed,speed,zero_smul,add_zero]

lemma reach (hx : 0<x) (hl : x<1) : ∃ t ∈ Ioo 0 (date G), radius G t=x := by
  have hh : Tendsto (radius G) (𝓝[<] (date G)) (𝓝 0) := by
    have hi := (radiusIn_end h.nonnegative h.strong (date G)).div_const (√18)
    rw [zero_div] at hi
    exact hi
  obtain ⟨b,hb,hp,he⟩ := (eventually_mem_nhdsWithin (a:=date G) (s:=Iio (date G)) |>.and
    ((eventually_gt_nhds h.time |>.filter_mono nhdsWithin_le_nhds).and
      (hh.eventually (gt_mem_nhds hx)))).exists
  have hc : ContinuousOn (radius G) (Icc 0 b) := fun u hu =>
    (h.falling (lt_of_le_of_lt hu.2 hb)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hp.le hc
    (show x∈Icc _ _ from ⟨he.le,by rw [h.start_radius];exact hl.le⟩)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.trans_lt hb⟩,ht'⟩
  intro e
  rw [←e,h.start_radius] at ht'
  exact hl.ne ht'.symm

end Range

end TripleLimit
end ThreeBody.Space
