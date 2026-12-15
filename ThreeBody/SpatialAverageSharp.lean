module

public import ThreeBody.SpatialAverageDistance

/-! # Sharp depth and a geometric test for eventual collision avoidance -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

/-- The coefficient of the separation at minima, in physical time. -/
def depth (M : Masses) (a : ℝ) (W d : E) :=
  ‖coefficient M a W d‖^2/(2*gm M)

lemma depth_pos (M : Masses) (ha : 0 < a) (hw : 0 < ‖W‖) :
    0 < depth M a W d ↔ Oblique W d := by
  rw [depth,div_pos_iff_of_pos_right (mul_pos two_pos (gm_pos M)),sq_pos_iff,
    norm_ne_zero_iff,nonzero M ha hw]

/-- The leading constants describe all sufficiently late real times and
all the local minima. The filter is nontrivial because the minima recur. -/
structure Sharp (M : Masses) (f : ℝ → Triple3) (a : ℝ) (W d : E) : Prop where
  spin : Tendsto (fun t => t^2 • BoundedPair.turn f t) atTop (𝓝 (coefficient M a W d))
  recurrent : (minima f).NeBot
  closest : Tendsto (fun t => t^4 * lengthAt f t) (minima f) (𝓝 (depth M a W d))
  lower : liminf (fun t => t^4 * lengthAt f t) atTop = depth M a W d

theorem sharp (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0))
    (hw : 0 < ‖W‖) (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (hl : 0 < l) (hx : RadialPhase.Close (fun t => pair (f t))
      (fun t => RadialPhase.radial (gm M) l θ t • d)) :
    Sharp M f (gm M/l^2) W d := by
  obtain ⟨g,_⟩ := RadialPhase.make_clock H h hz
  have hs := singular H.toFlight h hz hw (g.outer_ray hW) hl hx
  exact ⟨hs,late_minima g,pericenter_limit g hs,floor g hs⟩

theorem Sharp.avoids (h : Sharp M f a W d) (ho : Oblique W d)
    (ha : 0 < a) (hw : 0 < ‖W‖) :
    ∀ᶠ t in atTop, 0 < lengthAt f t := by
  have hc := (nonzero M ha hw).mpr ho
  filter_upwards [h.spin.eventually (isOpen_ne.mem_nhds hc)] with t ht
  by_contra! hn
  have hz := BoundedPair.turn_zero (le_antisymm hn (norm_nonneg _))
  exact ht (by rw [hz,smul_zero])

end Tidal.Average

end ThreeBody.Space
