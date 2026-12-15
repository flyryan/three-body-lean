module

public import ThreeBody.SpatialShearBudget
public import ThreeBody.SpaceFlyoutLinkImpulse

/-! # Total tidal work on any ordinary part of the outgoing ray -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

variable {g : Leg M f}
open RadialPhase (instant)

theorem Data.work (h : Data g σ d q a) (ht : g.T ≤ t)
    (ho : ∀ u ∈ Icc g.T t, Sundman.ordinary (f u)) :
    |instant M g.e f t-instant M g.e f g.T| ≤ 2*(M.G*M.m₁)*a/(2*g.v*d^2) := by
  have hh := mul_pos M.grav M.h₁
  have ha := mul_nonneg (mul_pos two_pos hh).le h.positive
  rw [←Real.norm_eq_abs]
  suffices ‖instant M g.e f t-instant M g.e f g.T‖ ≤
      2*(M.G*M.m₁)*a/(((2:ℕ):ℝ)*g.v*d^2) by simpa only [Nat.cast_ofNat] using this
  apply budget (n:=2) ha (by decide) ht h.pos h.clear
  intro u hu
  have hp := g.tail.positive hu.1
  refine ⟨_,Shooting.Slow.energy_rate g.law (g.inside hu.1) (ho u hu),?_⟩
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (force_size M hp (g.tail.clear hu.1)) (norm_nonneg _)).trans ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.speeds hu.1).2 (mul_pos two_pos hh).le)
    (pow_pos hp 3).le)
  unfold lengthAt innerRadius
  apply le_of_eq
  ring

end Tidal.Shear

end ThreeBody.Space
