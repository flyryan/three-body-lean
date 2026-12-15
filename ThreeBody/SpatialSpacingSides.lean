module

public import ThreeBody.SpatialSpacingCluster

/-! # Quadratic below the limiting velocity, cubic above it -/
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

variable {c : ℝ} {H : Curve φ} (g : Laws H c)
include g

omit g in
lemma left_regular (hk : k < H.tuned) : k ∉ H.spectrum := by
  intro h
  have h₀ : H.margin k = 0 := Metric.infDist_zero_of_mem h
  rw [H.below hk.le] at h₀
  exact (sub_pos.mpr hk).ne' h₀

/-- The collision-free side has a quadratic law with a positive limit. -/
theorem left_limit {ι : Type} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[<] H.tuned))
    (G : ∀ i, Sweep (φ (u i)) (u i)) :
    Tendsto (fun i => closest (G i)/(u i-H.tuned)^2) l (𝓝 (quadratic H)) := by
  have hr : ∀ᶠ i in l, u i < H.tuned := hu.eventually self_mem_nhdsWithin
  have h := closest_ratio H g.smooth (hu.mono_right nhdsWithin_le_nhds)
    G (hr.mono fun _ hi => left_regular hi)
  apply h.congr'
  filter_upwards [hr] with i hi
  rw [H.below hi.le,sub_sq_comm]

/-- On the side occupied by the sequence of contacts, the normalized
quadratic coefficient vanishes even if contacts themselves are allowed. -/
theorem right_limit {ι : Type} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] H.tuned))
    (G : ∀ i, Sweep (φ (u i)) (u i)) :
    Tendsto (fun i => closest (G i)/(u i-H.tuned)^2) l (𝓝 0) := by
  have h := ((hu.mono_right nhdsWithin_le_nhds).sub_const H.tuned).const_mul
    (quadratic H/c+1)
  rw [sub_self,mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hu.eventually self_mem_nhdsWithin,
    hu.eventually (right_bound g zero_lt_one)] with i hi hh
  have hp : 0 < u i-H.tuned := sub_pos.mpr hi
  have ht : 0 ≤ closest (G i) := le_trans (by positivity) (H.all_time (G i)).1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have hq := (div_lt_iff₀ (by positivity : 0 < (u i-H.tuned)^3)).mp (hh (G i))
  linarith only [hq]

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
