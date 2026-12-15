module

public import ThreeBody.SpatialPassageCommon

/-! # A complete speed test for linearly escaping bounded pairs -/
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
/-- The only way both outer speeds can converge. The limiting Kepler
binary must be a circle and the limiting escape velocity must be normal
to its plane. No lower bound on the initial or final separation is assumed. -/
theorem speed_limits_iff (H : MaximalFlight M Q V D f) (h : Outcome D f) :
    (speedLimit f .AB ∧ speedLimit f .AC) ↔
      ∃ X Y W T, Comparison M f X Y W T ∧ Circle X W := by
  constructor
  · intro hv
    have hd : Detection.Hyperbolic M D f := by
      by_contra hn
      exact (singular_speeds H h hn).2 .AB hv.1
    obtain ⟨X,Y,W,T,g⟩ := comparison H hd
    exact ⟨_,_,_,_,g,(two_limits g).mp hv⟩
  rintro ⟨_,_,_,_,g,hc⟩
  exact (two_limits g).mpr hc

/-- The speed-based list on the entire class of linearly escaping bounded
pairs. The two finite limits, whenever they both exist, are positive. -/
theorem classification (H : MaximalFlight M Q V D f) (h : Outcome D f) :
    LinearPair f ∧
    (Individual.Listed f ↔ speedLimit f .AB ∧ speedLimit f .AC) ∧
    (Individual.Listed f ↔ ∃ X Y W T, Comparison M f X Y W T ∧ Circle X W) := by
  have hl := on_escape H h
  have hi := speed_limits_iff H h
  have hs : Individual.Listed f ↔ ∃ X Y W T, Comparison M f X Y W T ∧ Circle X W := by
    refine ⟨fun hh => hi.mp (Individual.necessary hl hh),?_⟩
    rintro ⟨_,_,_,_,g,hc⟩
    exact (listed_iff g).mpr hc
  exact ⟨hl,hs.trans hi.symm,hs⟩

theorem planar_outcome (H : MaximalFlight M Q V D f) (h : Outcome D f)
    (hq : Shooting.planar Q) (hv : Shooting.planar V) :
    LinearPair f ∧ ¬ (speedLimit f .AB ∧ speedLimit f .AC) ∧ ¬ Individual.Listed f := by
  obtain ⟨hl,hs,_⟩ := classification H h
  have hn : ¬ (speedLimit f .AB ∧ speedLimit f .AC) := by
    by_cases hd : Detection.Hyperbolic M D f
    · exact planar_failure H hd hq hv
    exact fun hh => (singular_speeds H h hd).2 .AB hh.1
  exact ⟨hl,hn,mt hs.mp hn⟩

end Tidal.Passage

end ThreeBody.Space
