module

public import ThreeBody.SpatialProfilePericenter
public import ThreeBody.SpatialProfileBracket

/-! # Two-scale law for the minimum on a fixed physical window -/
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

/-- Both sequences come freely from the experiment. The clock need not
be synchronized to the orbit and the launch may hit a binary collision. -/
theorem window (g : Laws H c) (hu : Tendsto u atTop (𝓝 H.tuned))
    (G : ∀ j, Sweep (φ (u j)) (u j))
    (hv : Tendsto v atTop atTop)
    (hx : Tendsto (fun j => w j*(u j-H.tuned)) atTop (𝓝 x))
    (hy : Tendsto (fun j => w j/(v j)^2) atTop (𝓝 y)) :
    Tendsto (fun j => (w j)^2*low (G j).f (v j)) atTop
      (𝓝 (quadratic H*(x-c*P^2*y)^2)) := by
  obtain ⟨i,m,h₁,h₂,h₃⟩ := bracketing G hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (physical F hf g hu hv hx hy h₁) (physical F hf g hu hv hx hy h₂) ?_ ?_
  · exact h₃.mono fun j hj => mul_le_mul_of_nonneg_left hj.1 (sq_nonneg _)
  exact h₃.mono fun j hj => mul_le_mul_of_nonneg_left hj.2 (sq_nonneg _)

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
