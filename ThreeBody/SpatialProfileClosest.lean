module

public import ThreeBody.SpatialProfileVisit
public import ThreeBody.SpaceFlyoutStepsResult

/-! # Actual global minimizers inherit the universal time, including both minima of a tie -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
open Tidal.Shooting.Steps (Hit)
variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

theorem nearest (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j))
    (hm : ∀ᶠ j in atTop, Hit (G j).f (v j)) :
    Tendsto v atTop atTop ∧ Tendsto (fun j => (u j-H.tuned)*(v j)^2) atTop (𝓝 (c*P^2)) := by
  refine visit F hf g hp (hu.mono_right nhdsWithin_le_nhds) G
    (hm.mono fun _ h => h.1) ?_ ?_
  · exact (hu.eventually self_mem_nhdsWithin).mono fun _ h => ne_of_gt h
  refine (right_limit g hu G).congr' ?_
  filter_upwards [hm] with j hj
  rw [hj.2]
  rfl

theorem scaled_nearest (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝[>] H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j))
    (hm : ∀ᶠ j in atTop, Hit (G j).f (v j)) :
    Tendsto (fun j => √(u j-H.tuned)*v j) atTop (𝓝 (P*√c)) := by
  have hh := (nearest F hf g hp hu G hm).2.sqrt
  rw [Real.sqrt_mul (g.positive.le),Real.sqrt_sq hp.le,mul_comm] at hh
  refine hh.congr' ?_
  filter_upwards [hm,hu.eventually self_mem_nhdsWithin] with j hj hi
  rw [Real.sqrt_mul (sub_nonneg.mpr (le_of_lt hi)),Real.sqrt_sq hj.1]

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
