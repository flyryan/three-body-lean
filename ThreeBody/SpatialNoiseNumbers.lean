module

public import ThreeBody.SpatialNoiseVisit

/-! # Improved finite probability bounds with exact and rounded input -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
variable (H : Signal p)
include H

/-- For exact inputs the 22 contributing windows have probability
between 0.08730392 and 0.0887128 percent. -/
theorem exact_probability :
    fraction (success (fun _ => p) id) ∈ Icc (8730392/10^10) (887128/10^9) := by
  have he := finite_bound (R:=1/10^34) H (unperturbed H.one) le_rfl
    (by norm_num) (r:=198418/10^22) (s:=20162/10^21)
    (by norm_num) (by norm_num) (by norm_num [room]) (by norm_num) (by norm_num)
  convert he using 1
  norm_num [mem_Icc,success,event]

/-- The output may depend measurably on the nominal draw in any way.
Both velocities can shift, with arbitrary dependence. -/
theorem rounded_probability (h : Allowed p u v) :
    fraction (success u v) ∈ Icc (8256017/10^10) (9345655/10^10) := by
  have he := finite_bound (R:=1/10^34) H (from_allowed h) (by norm_num)
    (by norm_num) (r:=198418/10^22) (s:=20162/10^21)
    (by norm_num) (by norm_num) (by norm_num [room]) (by norm_num) (by norm_num)
  convert he using 1
  norm_num [mem_Icc,success,event]

theorem remove_contacts :
    let S := success (fun _ => p) id \ (Curve.constant H.one).spectrum
    fraction S ∈ Icc (8730392/10^10) (887128/10^9) := by
  intro S
  have hs : fraction S = fraction (success (fun _ => p) id) := by
    unfold S fraction Measure.real
    rw [measure_sdiff_null (negligible (Curve.constant H.one))]
  rw [hs]
  exact exact_probability H

end Tidal.Shooting.Noise

end ThreeBody.Space
