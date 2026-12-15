module

public import ThreeBody.SpatialAverageSharp

/-! # A necessary geometry for arbitrarily late collisions -/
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

/-- At any sufficiently late time, a nonzero limiting coefficient
excludes a collision. A zero coefficient alone cannot imply one. -/
theorem Sharp.only_if (h : Sharp M f a W d) (ha : 0 < a) (hw : 0 < ‖W‖)
    (hc : ∃ᶠ t in atTop, pair (f t) = 0) :
    (⟪W,d⟫ = 0 ∨ moment d W = 0) ∧
    Tendsto (fun t => t^4 * lengthAt f t) (minima f) (𝓝 0) := by
  have hn : ¬Oblique W d := by
    intro ho
    obtain ⟨t,ht,hp⟩ := (hc.and_eventually (h.avoids ho ha hw)).exists
    exact norm_pos_iff.mp (show 0 < ‖pair (f t)‖ from hp) ht
  have he := not_ne_iff.mp (mt (nonzero M ha hw).mp hn)
  refine ⟨or_iff_not_imp_left.mpr (by simpa [Oblique] using hn),?_⟩
  simpa only [depth,he,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div] using h.closest

/-- Existence of the constants, geometry, timing law, and lead terms from
the classification hypotheses alone. -/
theorem oblique_test (H : MaximalFlight M Q V D f) (h : Outcome D f)
    (hn : ¬Detection.Hyperbolic M D f) :
    ∃ (l θ : ℝ) (W d : E) (phase : ℝ → ℝ) (T C : ℝ), 0 < l ∧ 0 < ‖W‖ ∧ ‖d‖ = 1 ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      RadialPhase.Close (fun t => pair (f t)) (fun t => RadialPhase.radial (gm M) l θ t • d) ∧
      RadialPhase.Schedule f (gm M/l^2) (l^3/gm M) θ phase T C ∧
      Sharp M f (gm M/l^2) W d ∧
      (0 < depth M (gm M/l^2) W d ↔ Oblique W d) ∧
      (Oblique W d → ∀ᶠ t in atTop, Sundman.ordinary (f t)) := by
  have j := Ejection.journey H
  obtain ⟨l,θ,W,d,p,T,C,hl,hw,hd,hW,_,_,_,hx,hp⟩ := RadialPhase.spatial j h hn
  have hs := sharp j h ((h.singular_iff j).mp hn).1 hw hW hl hx
  have ha := div_pos (gm_pos M) (sq_pos_of_pos hl)
  refine ⟨l,θ,W,d,p,T,C,hl,hw,hd,hW,hx,hp,hs,depth_pos M ha hw,?_⟩
  intro ho
  filter_upwards [apart h,hs.avoids ho ha hw] with t ht hh
  exact Ejection.outside_regular ht.2 hh

end Tidal.Average

end ThreeBody.Space
