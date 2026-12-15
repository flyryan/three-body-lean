module

public import ThreeBody.SpatialSpacingSides

/-! # Comparing the closest separation with the limiting gaps on the same launch -/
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

open BoundedPair (lengthAt)
variable {c x : ℝ} {H : Curve φ} (g : Laws H c)
include g

def eventualGap (F : Sweep p k) := liminf (lengthAt F.f) atTop

theorem fourth {u : ℕ → ℝ} (hx : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 x))
    (G : ∀ n, Sweep (φ (place H n (u n))) (place H n (u n))) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^4 * eventualGap (G n))
      atTop (𝓝 (quadratic H*c^2)) := by
  have hp (n : ℕ) : 0 < place H n (u n)-H.tuned :=
    sub_pos.mpr ((H.above (n+1)).trans_le (in_interval H n (hx n)).1)
  have ht : Tendsto (fun n => place H n (u n)) atTop (𝓝[≠] H.tuned) :=
    tendsto_nhdsWithin_iff.mpr ⟨converges H hx,Eventually.of_forall
      fun n => (sub_pos.mp (hp n)).ne'⟩
  have h := (late_ratio H g.smooth ht G).mul ((offset_inside g hu).pow 2)
  refine h.congr fun n => ?_
  have hv := hp n
  unfold eventualGap
  field_simp

/-- The ratio of the worst encounter to the limiting gap is of order
one over the square of the pass number at each interior relative position. -/
theorem relative {u : ℕ → ℝ} (hx : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 x))
    (G : ∀ n, Sweep (φ (place H n (u n))) (place H n (u n))) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * (closest (G n)/eventualGap (G n)))
      atTop (𝓝 ((2*min x (1-x))^2)) := by
  have hc := g.positive
  have hp := (quadratic_bounds H g.smooth).1
  have h := (sixth g hx hu G).div (fourth g hx hu G) (by positivity)
  rw [show quadratic H * (min x (1-x) * (2*c))^2 / (quadratic H*c^2) =
      (2*min x (1-x))^2 by field_simp] at h
  refine h.congr fun n => ?_
  have hn : 0 < (n:ℝ)+1 := by positivity
  simp only [Pi.div_apply]
  by_cases hz : eventualGap (G n)=0
  · simp [hz]
  field_simp

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
