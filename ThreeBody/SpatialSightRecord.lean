module

public import ThreeBody.SpatialSightTurns
public import ThreeBody.SpatialSightFirst
public import ThreeBody.SpatialSightSecond

/-! # Changes of direction and turning points in actual distances -/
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
variable {i j : Side}

lemma continuous (hc : Flyout.Classical M Q V univ f) (i : Side) :
    Continuous (distance f i) := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (Passage.derivative i (hc.2.2 t (mem_univ t)).1).continuousAt.norm

/-- A fixed long side reverses direction forever. Both local extrema
occur within each sufficiently late interval of two limiting periods. -/
theorem Repeated.record (hr : Repeated M r l h v Q V f) (hv : 0 < v) :
    ∃ X Y W T, Comparison M f X Y W T ∧
      (∀ᶠ t in atTop, Passage.Sweep f l h t T) ∧ receding f T ∧
      ((inward f .AB .AC T v ∧ turning f .AB T) ∨
        (inward f .AC .AB T v ∧ turning f .AC T)) := by
  obtain ⟨X,Y,W,T,g,hp,ho,hh⟩ := hr.motion
  refine ⟨X,Y,W,T,g,hp,ho,?_⟩
  rcases hh with hb|hc
  · refine Or.inl ⟨hb,turns (continuous hr.newton _) g.law.duration hv hb ?_⟩
    filter_upwards [ho] with t ht
    obtain ⟨s,hs,hb,_⟩ := ht
    exact ⟨s,hs,hb⟩
  refine Or.inr ⟨hc,turns (continuous hr.newton _) g.law.duration hv hc ?_⟩
  filter_upwards [ho] with t ht
  obtain ⟨s,hs,_,hc⟩ := ht
  exact ⟨s,hs,hc⟩

end Tidal.Sight

end ThreeBody.Space
