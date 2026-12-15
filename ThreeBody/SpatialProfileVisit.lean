module

public import ThreeBody.SpatialProfileDeep

/-! # Timing every physical approach much deeper than the quadratic scale -/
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
variable (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun n : ℕ => F.date n/((n:ℝ)+1)) atTop (𝓝 P))
include hf

/-- The time can be chosen by any rule, including first entry or a tie.
It does not have to be the time of a local minimum. -/
theorem visit (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝 H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j))
    (hv : ∀ᶠ j in atTop, 0 ≤ v j) (hd : ∀ᶠ j in atTop, u j ≠ H.tuned)
    (hr : Tendsto (fun j => lengthAt (G j).f (v j)/(u j-H.tuned)^2) atTop (𝓝 0)) :
    Tendsto v atTop atTop ∧ Tendsto (fun j => (u j-H.tuned)*(v j)^2) atTop (𝓝 (c*P^2)) := by
  have ht := tiny_late H hu G hv (vanishing hu G hd hr)
  have hc := g.positive
  exact ⟨ht,cancel_time (u:=fun j => u j-H.tuned)
    (by positivity) (quadratic_bounds H g.smooth).1 ht (low_small H G hv hd hr)
      (uniform_window F hf g hu G ht)⟩

/-- Almost touching on this scale singles out the upper side, even if
the side of approach was not specified. -/
theorem side (g : Laws H c) (hp : 0 < P)
    (hu : Tendsto u atTop (𝓝 H.tuned)) (G : ∀ j, Sweep (φ (u j)) (u j))
    (hv : ∀ᶠ j in atTop, 0 ≤ v j) (hd : ∀ᶠ j in atTop, u j ≠ H.tuned)
    (hr : Tendsto (fun j => lengthAt (G j).f (v j)/(u j-H.tuned)^2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝[>] H.tuned) := by
  have hh := (visit F hf g hp hu G hv hd hr).2
  have hc := g.positive
  refine tendsto_nhdsWithin_iff.mpr ⟨hu,?_⟩
  filter_upwards [hh.eventually (lt_mem_nhds (by positivity : 0 < c*P^2))] with j hj
  exact sub_pos.mp (pos_of_mul_pos_left hj (sq_nonneg _))

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
