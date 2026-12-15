module

public import ThreeBody.SpaceFlyoutLinkOscillator

/-! # Exterior position, exterior velocity, spin and pair length in the new time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant)
variable {g : Leg M f}

namespace Ray
variable (H : Ray g α)
include H

lemma exterior (hs : 0 ≤ s) :
    HasDerivAt (jacobi M f ∘ α)
      (lengthAt f (α s) • deriv (jacobi M f) (α s)) s :=
  (Ejection.spectator_diff (g.physical (H.after hs))
    (g.tail.apart (H.after hs))).hasDerivAt.scomp _ (H.rate _ hs)

lemma retreat (hs : 0 ≤ s) :
    HasDerivAt (deriv (jacobi M f) ∘ α)
      (lengthAt f (α s) • Ejection.force M f (α s)) s :=
  (Ejection.spectator_law g.law (g.inside (H.after hs))
    (g.tail.apart (H.after hs))).scomp _ (H.rate _ hs)

lemma rotation (hs : 0 ≤ s) :
    HasDerivAt (BoundedPair.turn f ∘ α)
      (lengthAt f (α s) • moment (pair (f (α s))) (Bounds.field M (f (α s)))) s :=
  (BoundedPair.turn_rate g.law (g.inside (H.after hs))
    (g.tail.apart (H.after hs))).scomp _ (H.rate _ hs)

lemma radial (hs : 0 ≤ s) :
    HasDerivAt (lengthAt f ∘ α) (pairing f (α s)) s := by
  refine H.reference (ψ:=pairing f) (fun _ ht => g.length_cont ht.le)
    (fun _ ht => g.pairing_cont ht) ?_ hs
  intro t ht ho
  refine ⟨_,BoundedPair.length_rate (g.physical ht) ho,?_⟩
  have hp : 0 < ‖pair (f t)‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  rw [smul_eq_mul,lengthAt,innerRadius,Early.outward,pairing]
  field_simp

end Ray

end Slow

end Shooting
end Tidal

end ThreeBody.Space
