module

public import ThreeBody.SpatialSightConstant

/-! # When a line-of-sight rate has a limit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
def settles (x : ℝ → ℝ) := ∃ c : ℝ, Tendsto x atTop (𝓝 c)

variable {i : Side} (g : Comparison M f X Y W T)
include g

theorem absolute_limit (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P) (hk : k ≠ 0)
    (h : settles (fun t => |change f i t|)) :
    moment (unitEdge W) (moment (X 0) (Y 0)) = 0 := by
  obtain ⟨c,hc⟩ := h
  apply constant_absolute g hk (c:=c)
  exact fun t => tendsto_nhds_unique (phase_rate g hs t).abs
    (hc.comp (Passage.phases g.law.duration t))

theorem signed_limit (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P)
    (h : moment (unitEdge W) (moment (X 0) (Y 0)) = 0) :
    Tendsto (change f i) atTop (𝓝 ‖W‖) := by
  have hz (t : ℝ) : ⟪unitEdge W,Y t⟫ = 0 := by
    apply orthogonal (norm_pos_iff.mp (area_pos g)) h
    rw [← Passage.same_moment g t,normal_second]
  have hv := (approximation g hs).add_const ‖W‖
  simpa only [profileAt,hz,mul_zero,add_zero,sub_add_cancel,zero_add] using! hv

/-- Signed or absolute, the derivative of either long distance converges
exactly when the limiting plane is normal to W. Eccentricity is unrestricted. -/
theorem criterion (hs : ∀ P, vector i P = Flyout.offset M P + k • pair P) (hk : k ≠ 0) :
    (settles (change f i) ↔ moment (unitEdge W) (moment (X 0) (Y 0)) = 0) ∧
    (settles (fun t => |change f i t|) ↔ moment (unitEdge W) (moment (X 0) (Y 0)) = 0) := by
  refine ⟨⟨?_,fun h => ⟨_,signed_limit g hs h⟩⟩,
    ⟨absolute_limit g hs hk,fun h => ⟨_,(signed_limit g hs h).abs⟩⟩⟩
  rintro ⟨v,hv⟩
  exact absolute_limit g hs hk ⟨|v|,hv.abs⟩

end Tidal.Sight

end ThreeBody.Space
