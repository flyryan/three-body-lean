module

public import ThreeBody.SpatialWaitResults
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Sampling laws near the limit and the isolated collision velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
/-- The measure has local density a in the strong sense that the same
relative error bound holds on every measurable subset of a neighborhood.
It may have atoms or a singular component away from that neighborhood. -/
def Flat (μ : Measure ℝ) (x a : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ U ∈ 𝓝 x, ∀ E ⊆ U, MeasurableSet E →
    |μ.real E - a * volume.real E| ≤ ε * volume.real E

/-- At each isolated collision setting, mass in a radius-r interval
is little-o of r^(2/3). No uniformity in the pass number is required. -/
def Sparse (H : Curve φ) (μ : Measure ℝ) : Prop := ∀ n : ℕ,
  Tendsto (fun r : ℝ => μ.real (Icc (H.contact n-r) (H.contact n+r))/r^((2:ℝ)/3))
    (𝓝[>] 0) (𝓝 0)

def constant (H : Curve φ) (c : ℝ) : ℝ := 3*(c/quadratic H)^((1:ℝ)/3)

def Rate (H : Curve φ) (c : ℝ) (μ : Measure ℝ) (a : ℝ) : Prop :=
  Tendsto (fun R : ℝ => μ.real (close φ R)/R^((1:ℝ)/3)) (𝓝[>] 0) (𝓝 (a*constant H c))

/-- Subevents may vary arbitrarily as the target shrinks. -/
def Event (φ : ℝ → ℝ) (A : ℝ → Set ℝ) : Prop :=
  ∀ᶠ R : ℝ in 𝓝[>] 0, MeasurableSet (A R) ∧ A R ⊆ close φ R

lemma total (H : Curve φ) : Event φ (close φ) := by
  filter_upwards [hsmall.eventually (gt_mem_nhds zero_lt_one)] with R hr
  exact ⟨measurable_close H hr.le, Subset.rfl⟩

lemma Event.complement {A : ℝ → Set ℝ} (h : Event φ A) (H : Curve φ) :
    Event φ (fun R => close φ R \ A R) := by
  filter_upwards [h,total H] with R ha hR
  exact ⟨hR.1.diff ha.1, sdiff_subset⟩

lemma constant_pos (g : Laws H c) : 0 < constant H c := by
  have hc := g.positive
  have hq := (quadratic_bounds H g.smooth).1
  unfold constant
  positivity

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
