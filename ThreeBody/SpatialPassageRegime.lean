module

public import ThreeBody.SpatialAverageGeometry

/-! # A leading spin term at the actual closest passes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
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
/-- A nonzero leading term in the angular momentum on approach to
a radial Kepler motion. This does not require the power to be two. -/
structure Approach (M : Masses) (f : ℝ → Triple3) (m : ℕ) (C d W : E) : Prop where
  clock : Nonempty (Clock M f)
  power : 0 < m
  nonzero : C ≠ 0
  spin : Tendsto (fun t => t^m • BoundedPair.turn f t) atTop (𝓝 C)
  unit : ‖d‖ = 1
  direction : Tendsto (lenz M f) atTop (𝓝 (-d))
  velocity : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)
  leaving : 0 < ‖W‖

def gap (M : Masses) (C : E) := ‖C‖^2/(2*gm M)

variable (g : Approach M f m C d W)
include g

lemma available : (minima f).NeBot := Average.late_minima g.clock.some

lemma gap_pos : 0 < gap M C :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr g.nonzero)) (mul_pos two_pos (gm_pos M))

lemma depth : Tendsto (fun t => t^(2*m) * lengthAt f t) (minima f) (𝓝 (gap M C)) :=
  Average.pericenter_limit g.clock.some g.spin

lemma away : ∀ᶠ t in atTop, 0 < lengthAt f t := by
  filter_upwards [g.spin.eventually (isOpen_ne.mem_nhds g.nonzero)] with t ht
  by_contra! hn
  have hz := BoundedPair.turn_zero (le_antisymm hn (norm_nonneg _))
  exact ht (by rw [hz,smul_zero])

lemma regular : ∀ᶠ t in atTop, Sundman.ordinary (f t) := by
  let z := g.clock.some
  filter_upwards [away g,z.late] with t ht hs
  exact Ejection.outside_regular (z.separation_pos hs) ht

lemma normal : ∀ᶠ t in minima f, ⟪pair (f t),pair (deriv f t)⟫ = 0 := by
  let z := g.clock.some
  filter_upwards [at_minima,(eventually_gt_atTop z.T).filter_mono minima_top] with t hm ht
  have hp := z.station ht (.inl hm)
  rw [RadialPhase.Frequency.sine,mul_eq_zero] at hp
  exact hp.resolve_left (div_pos z.positive (gm_pos M)).ne'

end Tidal.Passage

end ThreeBody.Space
