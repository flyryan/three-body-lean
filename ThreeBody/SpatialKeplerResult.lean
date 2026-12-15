module

public import ThreeBody.SpatialKeplerEnergy
public import ThreeBody.SpatialKeplerExample

/-! # The limiting escape velocity and binary energy of every recognized trajectory -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

open Enclosures

/-- Estimates in physical time. The vector is the velocity of A relative
to the center of mass of B and C. The energy is per unit reduced mass. -/
def Limits (M : Masses) (f : ℝ → Triple3) : Prop :=
  ∃ (U : E) (e : ℝ), 0 < ‖U‖ ∧ e < 0 ∧
    Tracks 1 (fun t => Flyout.offset M (deriv f t)) (fun _ => U) ∧
    Tracks 3 (fun t => specific M (f t) (deriv f t)) (fun _ => e)

theorem limits (H : MaximalFlight M Q V D f) (hh : Detection.Hyperbolic M D f) :
    Limits M f := by
  obtain ⟨h⟩ := from_detection H hh
  obtain ⟨U,hu,hv⟩ := h.escape_velocity
  obtain ⟨e,he,ha⟩ := h.energy
  exact ⟨U,e,h.bounds.pace.trans_le hu,
    he.trans_lt (neg_neg_of_pos (div_pos (gm_pos M) h.bounds.length)),hv,ha⟩

theorem recognized {p : Problem} (hp : p.Valid) (H : p.Flight hp D f)
    (hs : Detect.search p n = true) : Limits (p.system hp).physical f := by
  obtain ⟨_,he⟩ := Detect.search_sound hs
  exact limits H (he D f H)

theorem example_limits :
    let p := initialCase 9 5 1
    ∃ hp : p.Valid, ∃ D f, p.Flight hp D f ∧ Limits (p.system hp).physical f := by
  obtain ⟨hp,D,f,H,_,hm⟩ := first_flight
  exact ⟨hp,D,f,H,limits H hm⟩

end Tidal.Scattering

end ThreeBody.Space
