module

public import ThreeBody.SpatialSpacingGain

/-! # The exact inverse-cube spacing of consecutive collision velocities -/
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

variable (H : Curve φ)

def launchSlope (n : ℕ) :=
  Variation.factor (passSpin φ (n+1)) (response H) (H.contact n) (H.contact (n+1))

lemma slope_limit (hv : ContDiffAt ℝ 1 φ H.tuned) :
    Tendsto (launchSlope H) atTop (𝓝 (response H)) := by
  have hu : Tendsto (fun n : ℕ => H.contact (n-1)) atTop (𝓝 H.tuned) :=
    H.accumulates.comp (tendsto_sub_atTop_nat 1)
  have ht := (two_launches H H.aims.small hv hu H.accumulates).comp
    (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,Nat.add_sub_cancel] at ht
  exact ht

lemma rise (n : ℕ) :
    launchSlope H n * (H.contact n-H.contact (n+1)) = increment φ n (H.contact n) := by
  rw [launchSlope,factor_apply,increment,passSpin,passSpin,passSpin,(H.index (n+1)).2,
    (H.index n).2]

lemma slope_lower (hv : ContDiffAt ℝ 1 φ H.tuned) : 0 < response H :=
  lt_of_lt_of_le (by norm_num) (positive_response H H.aims.small hv).1

lemma divided (hv : ContDiffAt ℝ 1 φ H.tuned)
    (h : Tendsto (fun n : ℕ => ((n:ℝ)+1)^3*increment φ n (H.contact n)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^3*(H.contact n-H.contact (n+1)))
      atTop (𝓝 (a/response H)) := by
  have hs := slope_limit H hv
  refine (h.div hs (slope_lower H hv).ne').congr' ?_
  filter_upwards [hs.eventually (lt_mem_nhds (slope_lower H hv))] with n hn
  simp only [Pi.div_apply,←rise]
  field_simp

theorem separation (hv : ContDiffAt ℝ 1 φ H.tuned)
    {W d : E} {e θ L : ℝ} (F : Sweep (φ H.tuned) H.tuned)
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L)
    (m : Average.Match (φ H.tuned) F.f e l θ W d) :
    let P := 2*π/(l^3/2)
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^3*(H.contact n-H.contact (n+1)))
      atTop (𝓝 (4*√L/P^2/response H)) := by
  apply divided H hv
  have hh := (scaled_gain H F hr m).sub (replacement H F)
  rw [sub_zero] at hh
  refine hh.congr fun n => ?_
  ring

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
