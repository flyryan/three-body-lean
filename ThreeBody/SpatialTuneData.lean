module

public import ThreeBody.SpatialTuneCompare

/-! # Bounds on the radius, energy and torque for two trials -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

open Newton.Ribbon.Sec (Bound)
namespace Matched
variable {δ : ℝ} {F : Sweep p k} {G : Sweep q l} (K : Matched F G b δ)
include K

lemma span (hs : 0 ≤ s) :
    Bound (scale (runway b s) δ) (11/10) 1 (F.radius s) (G.radius s) :=
  (K.near hs).radius

lemma change (hs : 0 ≤ s) :
    Bound (scale (runway b s) δ) (6/5) 2 (F.line s) (G.line s) := by
  refine ⟨F.line_band hs,G.line_band hs,?_⟩
  have hn := (K.span hs).rise
  rw [Real.norm_eq_abs,one_mul] at hn
  rw [Real.norm_eq_abs,line,line,sub_sub_sub_cancel_right,←mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left hn two_pos.le

lemma spins (hs : 0 ≤ s) :
    Bound (scale (runway b s) δ) (11/1000) (1/10) (F.spin s) (G.spin s) := by
  refine ⟨F.spin_band hs,G.spin_band hs,?_⟩
  rw [Real.norm_eq_abs]
  linarith only [K.equal_time hs,K.initial_distance,(K.near hs).ample,K.joint.pos,
    abs_sub_abs_le_abs_sub (F.spin s-G.spin s) (k-l)]

lemma thermal (hs : 0 ≤ s) :
    Bound (scale (runway b s) δ) (1/5) (2/1000) (4+2*F.heat s) (4+2*G.heat s) := by
  refine ⟨?_,?_,?_⟩
  · rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [(F.energy hs).1,(F.energy hs).2]
  · rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [(G.energy hs).1,(G.energy hs).2]
  have hh : |F.heat s-G.heat s| ≤ 9/500*δ := (K.near hs).temperature
  rw [Real.norm_eq_abs,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos two_pos]
  linarith only [hh,(K.near hs).ample,K.joint.pos]

lemma fluxes (hs : 0 ≤ s) :
    Bound (scale (runway b s) δ) (1/100) (1/1000) (F.flux s) (G.flux s) := by
  have L := K.near hs
  have hh := L.position.innerProd L.tidal
  rw [F.point_tide,G.point_tide] at hh
  refine ⟨F.influence hs,G.influence hs,hh.rise.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ L.amplitude.le
  have hv := pow_le_pow_left₀ (by norm_num) L.floor 3
  have hb := L.high
  field_simp
  linarith only [hv]

end Matched

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
