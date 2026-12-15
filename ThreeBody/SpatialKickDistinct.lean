module

public import ThreeBody.SpatialKickDirections

/-! # Different parameters give genuinely different velocity triples -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

namespace Directions
variable (g : Directions M Q V)

lemma scale_zero (t : ℝ) : g.scale t = 0 ↔ t = 0 := by
  unfold scale factor
  have hp := cost_positive M g.nonzero (g.direction t)
  have hr := mul_pos (outer_pos M) g.radial
  rw [div_eq_zero_iff,or_iff_left hp.ne',neg_eq_zero,mul_eq_zero,or_iff_right two_ne_zero,
    direction,mixed_shift,g.tangent,zero_add,mul_eq_zero,or_iff_left hr.ne']

lemma scale_cancel (hx : x ≠ 0) (h : t • x = s • x) : t = s := by
  have he : (t-s) • x = 0 := by rw [sub_smul,h,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hx)

theorem injective : Function.Injective g.launch := by
  intro s t h
  have hc : g.scale s = g.scale t := by
    have hp := congrArg pair h
    rw [launch,launch,mirror,mirror,shift_pair,shift_pair] at hp
    exact scale_cancel g.nonzero (add_left_cancel hp)
  by_cases he : g.scale s = 0
  · exact ((g.scale_zero s).mp he).trans ((g.scale_zero t).mp (hc ▸ he)).symm
  have hv := congrArg (Flyout.offset M) h
  rw [launch,launch,mirror,mirror,shift_outer,shift_outer] at hv
  have hw : g.scale s • g.direction s = g.scale t • g.direction t := add_left_cancel hv
  rw [←hc] at hw
  have hy : Flyout.offset M Q ≠ 0 := by
    intro hy
    have hz := g.radial
    rw [hy,inner_zero_left] at hz
    exact lt_irrefl _ hz
  have hd := smul_right_injective E he hw
  exact scale_cancel hy (add_left_cancel (a:=g.b) hd)

end Directions

end Tidal.Retune

end ThreeBody.Space
