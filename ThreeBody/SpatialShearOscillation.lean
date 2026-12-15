module

public import ThreeBody.SpatialShearAlways

/-! # Both large and small separations recur on a controlled schedule -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)

variable (H : MaximalFlight mass lineUp V D f) (h : Profile p s V)
include H h


lemma outside (hs : s ≠ 0) (hT : 0 ≤ T) :
    ∃ t ∈ Icc T (T+1), 1/10 < lengthAt f t := by
  obtain ⟨v,_,hT'⟩ := leaves H h
  by_contra! hn
  have ha := le_add_of_nonneg_right zero_le_one (a:=T)
  have hu := increase (p₀:=fun t => Detection.dilation f t-7*t) ha (by
    intro t ht
    have hp := hT.trans ht.1
    have ho := (separation_bounds H h hs hp).1
    obtain ⟨_,hv,hv'⟩ := (H.flight.laws t (hT'.future hp)).regular ho
    have hr : 0 < ‖pair (f t)‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
    refine ⟨_,(Detection.virial hv.hasDerivAt hv' hr).sub
      ((hasDerivAt_id' t).const_mul 7),?_⟩
    have hc : ‖pair (f t)‖ ≤ 1/10 := hn t ht
    have hh : 20 ≤ gm mass / ‖pair (f t)‖ := by
      rw [show gm mass = 2 by norm_num [gm,mass],le_div_iff₀ hr]
      linarith only [hc]
    have he : |Detection.effect mass f t| ≤ (1/10)*(1/8) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hc (tide H h hp) (norm_nonneg _) (by norm_num))
    linarith only [energy_floor H h hs hp,hh,(abs_le.mp he).1])
  linarith only [hu,(abs_le.mp (dilation_bound H h hT)).1,
    (abs_le.mp (dilation_bound H h (hT.trans ha))).2]

lemma inside (hT : 0 ≤ T) :
    ∃ t ∈ Ioo T (T+13), lengthAt f t ≤ ((10001/10000)*|s|)^2 := by
  obtain ⟨v,_,hT'⟩ := leaves H h
  let g : Leg mass f := ⟨_,_,_,_,_,H.flight,hT'⟩
  have hk : gm mass = 2 := by norm_num [gm,mass]
  obtain ⟨t,ht,hb⟩ := visit g hT (fun u hu => (tide H h (hT.trans hu)).trans
    (show (1:ℝ)/8 ≤ gm mass/(4*2^2) by rw [hk]; norm_num))
  have hw : BoundedPair.window mass 2 < 13 := by
    rw [BoundedPair.window,hk,Real.sqrt_lt' (by norm_num)]
    norm_num
  have he : t < T+BoundedPair.window mass 2 := ht.2
  have h₁ : T < t := ht.1
  rw [hk] at hb
  exact ⟨t,⟨h₁,he.trans (add_lt_add_right hw _)⟩,(show lengthAt f t ≤ ‖BoundedPair.turn f t‖^2 by
    linarith only [hb]).trans (pow_le_pow_left₀ (norm_nonneg _)
      (momentum_upper H h (hT.trans h₁.le)) 2)⟩

end Example

end Tidal.Shear

end ThreeBody.Space
