module

public import ThreeBody.SpaceFlyoutKickVirialError

/-! # Physical derivatives of the two virial corrections -/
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
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

open RadialPhase (instant outside)
variable {R u F W j' : ℝ}

namespace Kick
def A (f : ℝ → Triple3) (s : ℝ) := first (lengthAt f s) (signed f s) (pairing f s)
def B₂ (f : ℝ → Triple3) (s : ℝ) := second (lengthAt f s)
def C (f : ℝ → Triple3) (e t : ℝ) :=
  defect (lengthAt f t) (signed f t) (pairing f t) (instant mass e f t)
    (Detection.effect mass f t) (drive (f t))
end Kick

open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

lemma pythagoras (ht : 0 ≤ t) :
    pairing f t^2 = 2*instant mass g.leg.e f t*lengthAt f t^2 +
      4*lengthAt f t - signed f t^2 := by
  have he := (Slow.of_chosen g).impulse_sq ht
  rw [Slow.impulse,norm_smul_of_nonneg (g.positive ht).le,mul_pow] at he
  have hh := moment_norm (pair (f t)) (pair (deriv f t))
  change ‖BoundedPair.turn f t‖^2 = lengthAt f t^2 * _ - pairing f t^2 at hh
  change lengthAt f t^2 * _ = 2*instant mass g.leg.e f t*lengthAt f t^2+_ at he
  rw [he,g.spin_norm ht,sq_abs] at hh
  linarith only [hh]

lemma radius (ht : 0 ≤ t) : HasDerivAt (lengthAt f) (pairing f t / lengthAt f t) t :=
  BoundedPair.length_rate (g.physical ht) (g.never ht)

lemma first_law (ht : 0 ≤ t) :
    HasDerivAt (A f) (15/2 - 12*lengthAt f t^2 + C f g.leg.e t) t := by
  have hh := g.leg.pairing_rate (t:=t) ht (g.never ht)
  rw [central] at hh
  exact derivative_first (g.positive ht) (g.pythagoras ht) rfl rfl rfl
    (g.radius ht) (g.signed_rate ht) hh

lemma second_law (ht : 0 ≤ t) :
    HasDerivAt (B₂ f) (two (lengthAt f t) (signed f t) (pairing f t)) t :=
  derivative_second (g.positive ht) rfl (g.radius ht) _

lemma launch :
    lengthAt f 0 = 1 ∧ signed f 0 = k ∧ A f 0 = 0 ∧ B₂ f 0 = 2/3 := by
  have hr : lengthAt f 0 = 1 := by
    change ‖pair (f 0)‖ = _
    rw [g.run.position,initial_pair,base_norm]
  have hd : pairing f 0 = 0 := by
    rw [pairing,g.run.position,g.run.velocity.deriv,initial_pair,velocity_pair,
      real_inner_smul_right]
    simp [dot3,base,normal]
  refine ⟨hr,(Slow.of_chosen g).at_launch,?_,?_⟩
  · rw [A,first,hd,mul_zero]
  rw [B₂,second,hr]
  norm_num

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
