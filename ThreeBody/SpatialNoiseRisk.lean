module

public import ThreeBody.SpatialNoiseDistinct

/-! # One certificate for probabilities of both near misses and exact contact -/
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
variable {x y z : ℝ} {hp : 1 ≤ p}
structure Risk (p : ℝ) : Prop where
  exact : let S := success (fun _ => p) id
    MeasurableSet S ∧ fraction S ∈ Icc (8730392/10^10) (887128/10^9)
  smaller : ∀ R ∈ Ioc (0:ℝ) (1/10^30), MeasurableSet (event (fun _ => p) id R) ∧
    fraction (event (fun _ => p) id R) ∈ Icc (872/1000*10^14*√R) (888/1000*10^14*√R)
  robust : ∀ u v, Allowed p u v → Measurable u → Measurable v →
    MeasurableSet (success u v) ∧ fraction (success u v) ∈ Icc (8256017/10^10) (9345655/10^10)
  contact : ∀ d ∈ Icc 0 room, ∀ u v, Perturb p d u v → Measurable u → Measurable v →
    MeasurableSet (collision u v) ∧ fraction (collision u v) ≤ 44*10^12*d ∧
    (Separate u v → fraction (collision u v) = 0)
  sharp : ∀ d ∈ Icc 0 room, chances p d = Icc 0 (44*10^12*d)
  small_case : chances p (1/10^18) = Icc 0 (44/10^6)

theorem from_signal (H : Signal p) : Risk p := by
  have hd : (0:ℝ) ≤ room := by norm_num [room]
  refine ⟨⟨?_,exact_probability H⟩,fun R h => ⟨?_,scale H h.1 h.2⟩,
    fun u v h hu hv => ⟨success_measurable h hu hv,rounded_probability H h⟩,
    fun d hd u v h hu hv => ⟨measurable_collision h hd.2 hu hv,bound H h hd.1 hd.2,
      zero h hd.2⟩,fun d hd => exact_range H hd.1 hd.2,explicit_range H⟩
  · exact event_measurable (unperturbed H.one) hd measurable_const measurable_id
      (R:=1/10^34) (by norm_num)
  exact event_measurable (unperturbed H.one) hd measurable_const measurable_id
    (h.2.trans (by norm_num))

end Tidal.Shooting.Noise

end ThreeBody.Space
