module

public import ThreeBody.SpaceFlyoutLinkCompact

/-! # Quantitative time growth uniform in the transverse spin -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

namespace Trial
variable (g : Trial p k D f)
include g

lemma height (ht : 0 ≤ t) :
    500 + 49/50*p*t ≤ ⟪axis,jacobi mass f t⟫ := by
  have hh := increase (p₀:=fun s => ⟪axis,jacobi mass f s⟫ - (49/50*p)*s) ht (by
    intro s hs
    have hd := (Ejection.spectator_diff (g.physical hs.1) (g.tail.apart hs.1)).hasDerivAt
    have hv := ((hasDerivAt_const s axis).inner ℝ hd).sub
      ((hasDerivAt_id' s).const_mul (49/50*p))
    simp only [inner_zero_left,add_zero,mul_one] at hv
    exact ⟨_,hv,sub_nonneg.mpr (g.height_rate hs.1)⟩)
  rw [show jacobi mass f 0 = (500:ℝ) • axis by rw [jacobi,g.run.position,Tilt.initial_offset],
    real_inner_smul_right,real_inner_self_eq_norm_sq,Tilt.axis_norm] at hh
  linarith only [hh]

variable (H : Ray g.leg α)
include H

lemma first_length (hs : 0 ≤ s) : 1 - (11/10)*s ≤ lengthAt f (α s) := by
  have hh := increase (p₀:=fun u => lengthAt f (α u) + (11/10)*u) hs (by
    intro v hv
    have hd := (H.radial hv.1).add ((hasDerivAt_id' v).const_mul (11/10))
    rw [mul_one] at hd
    exact ⟨_,hd,by linarith only [(abs_le.mp (g.radial (H.nonneg hv.1))).1]⟩)
  rw [H.start,lengthAt,innerRadius,g.run.position,Tilt.initial_pair,Tilt.base_norm] at hh
  linarith only [hh]

lemma first_time (hs : 0 ≤ s) : s - (11/20)*s^2 ≤ α s := by
  have hh := increase (p₀:=fun u => α u - (u - (11/20)*u^2)) hs (by
    intro v hv
    have hd := (H.rate _ hv.1).sub ((hasDerivAt_id' v).sub
      (((hasDerivAt_id' v).pow 2).const_mul (11/20)))
    refine ⟨_,hd,?_⟩
    norm_num
    linarith only [g.first_length H hv.1])
  rw [H.start] at hh
  linarith only [hh]

lemma later_time (hs : 0 ≤ s) : 2*s ≤ 11/10 + (17/4)*α s := by
  have hh := increase (p₀:=fun u => pairing f (α u) + (17/4)*α u - 2*u) hs (by
    intro v hv
    have hd := ((H.dilation hv.1).add ((H.rate _ hv.1).const_mul (17/4))).sub
      ((hasDerivAt_id' v).const_mul 2)
    rw [mul_one,show gm mass = 2 by norm_num [gm,Tilt.mass]] at hd
    have hp := H.nonneg hv.1
    refine ⟨_,hd,?_⟩
    have hq : 0 ≤ 2*instant mass g.leg.e f (α v)+Detection.effect mass f (α v)+17/4 := by
      linarith only [(g.energy hp).1,(abs_le.mp (g.small_effect hp)).1]
    linarith only [mul_nonneg hq (show 0 ≤ lengthAt f (α v) from norm_nonneg _)])
  have hx : pairing f 0 = 0 := by
    rw [pairing,g.run.position,g.run.velocity.deriv,Tilt.initial_pair,Tilt.velocity_pair,
      real_inner_smul_right]
    simp [dot3,Tilt.base,Tilt.normal]
  rw [H.start,hx] at hh
  linarith only [hh,(abs_le.mp (g.radial (H.nonneg hs))).2]

theorem forward (hs : 0 ≤ s) : s/4 ≤ α s := by
  rcases le_total s (4/3) with h|h
  · nlinarith only [hs,h,g.first_time H hs]
  linarith only [h,g.later_time H hs]

end Trial

end Slow

end Shooting
end Tidal

end ThreeBody.Space
