module

public import ThreeBody.SpatialSpacingSixth

/-! # Sharp cubic behavior within each interval between collisions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {c x : ℝ} {H : Curve φ} (g : Laws H c)
include g

lemma squared_width :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * width H n) atTop (𝓝 0) := by
  refine (g.spacing.div_atTop count).congr fun n => ?_
  have h : 0 < (n:ℝ)+1 := by positivity
  field_simp

lemma lower_offset :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(H.contact (n+1)-H.tuned)) atTop (𝓝 c) := by
  have h := g.offset.sub (squared_width g)
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  unfold width
  ring

lemma offset_inside {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(place H n (u n)-H.tuned)) atTop (𝓝 c) := by
  have h := (lower_offset g).add (hu.mul (squared_width g))
  rw [mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  unfold place
  ring

/-- The limit profile repeats in every shrinking interval between contacts. -/
theorem profile {u : ℕ → ℝ} (hx : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 x))
    (G : ∀ n, Sweep (φ (place H n (u n))) (place H n (u n))) :
    Tendsto (fun n => closest (G n) / (place H n (u n)-H.tuned)^3) atTop
      (𝓝 ((quadratic H/c)*(2*min x (1-x))^2)) := by
  have hc := g.positive
  have hh := (sixth g hx hu G).div ((offset_inside g hu).pow 3) (by positivity)
  rw [show quadratic H * (min x (1-x)*(2*c))^2 / c^3 =
    (quadratic H/c)*(2*min x (1-x))^2 by field_simp] at hh
  refine hh.congr fun n => ?_
  have hn : 0 < (n:ℝ)+1 := by positivity
  have ha := sub_pos.mpr ((H.above (n+1)).trans_le (in_interval H n (hx n)).1)
  simp only [Pi.div_apply]
  field_simp

theorem midpoint (G : ∀ n, Sweep (φ (place H n (1/2))) (place H n (1/2))) :
    Tendsto (fun n => closest (G n) / (place H n (1/2)-H.tuned)^3) atTop
      (𝓝 (quadratic H/c)) := by
  convert profile g (u:=fun _ => 1/2) (fun _ => by constructor <;> norm_num)
    tendsto_const_nhds G using 2
  norm_num

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
