module

public import ThreeBody.SpatialPassageCenter
public import ThreeBody.SpatialPassageClassification
public import ThreeBody.SpatialPassageMeasured
public import ThreeBody.SpatialPassageExample

/-! # Criteria for each individual side across both kinds of escape -/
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
/-- In the escape regime, an eventual bound on even one relative speed
is equivalent to a positive lower bound on all late binary separations. -/
theorem velocity_bound_iff (H : MaximalFlight M Q V D f) (h : Outcome D f) (i : Side) :
    (∃ B : ℝ, ∀ᶠ t in atTop, rate f i t ≤ B) ↔ Detection.Hyperbolic M D f := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra hn
    obtain ⟨T,hT⟩ := eventually_atTop.mp hB
    obtain ⟨t,ht,_,hv⟩ := (singular_speeds H h hn).1 T B
    exact (hv i).not_ge (hT t ht.le)
  intro hd
  obtain ⟨_,_,_,_,g⟩ := comparison H hd
  exact bounded g i

/-- For an individual long side, a finite speed limit is equivalent to
the explicit hodograph identity for the unique regular limiting orbit. -/
theorem single_criterion (H : MaximalFlight M Q V D f) (h : Outcome D f) (hk : k ≠ 0)
    (i : Side) (hs : ∀ V, vector i V = Flyout.offset M V + k • pair V) :
    speedLimit f i ↔ ∃ X Y W T, Comparison M f X Y W T ∧ centered M W (X 0) (Y 0) k := by
  constructor
  · intro hv
    have hd : Detection.Hyperbolic M D f := by
      by_contra hn
      exact (singular_speeds H h hn).2 i hv
    obtain ⟨_,_,_,_,g⟩ := comparison H hd
    exact ⟨_,_,_,_,g,(one_limit_iff g hk i hs).mp hv⟩
  rintro ⟨_,_,_,_,g,hh⟩
  exact (one_limit_iff g hk i hs).mpr hh

end Tidal.Passage

end ThreeBody.Space
