module

public import ThreeBody.SpaceFlyoutKickAxis

/-! # A symmetric rational enclosure for the exact force coefficient -/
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

/-- Normalized distances to the two inner bodies. In these units the
distance to their barycenter is one. -/
structure Sides (a b : ℝ) : Prop where
  pos : 0 < a
  pos' : 0 < b
  small : a^2+b^2 ≤ 2+2/800000
  product : a*b ∈ Icc (1-1/800000) (1+1/800000)
  average : (a+b)/2 ∈ Icc (1:ℝ) (1+1/800000)
  big : 2 ≤ a^2+b^2

lemma sides (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (he : d ≤ 1/800000)
    (hx : k^2 ≤ 4*d) (hl : a^2 = 1+d+k) (hr : b^2 = 1+d-k) :
    Sides a b := by
  have hu : a*b ≤ 1+d := by linarith only [hl,hr,sq_nonneg (a-b)]
  have hv : 1-d ≤ a*b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hl,hr]
    linarith only [hx]
  refine ⟨ha,hb,by linarith,⟨by linarith,by linarith⟩,⟨?_,?_⟩,by linarith⟩
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hl,hr,hv]
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hl,hr,hu,he]

def factorQ (a b : ℝ) := (a^2+a*b+b^2)/((a*b)^3*((a+b)/2))

namespace Sides
variable (H : Sides a b)
include H

lemma potential : |(a+b)/2/(a*b)-1| ≤ 3/1000000 := by
  have hh := H.pos
  have hi := H.pos'
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith only [H.average.1,H.average.2,H.product.1,H.product.2]

lemma denominator :
    (a*b)^3*((a+b)/2) ∈ Icc (1-4/1000000) (1+6/1000000) := by
  have ha := H.pos
  have hb := H.pos'
  constructor
  · exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) H.product.1 3)
      H.average.1 (by norm_num) (by positivity))
  · exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) H.product.2 3)
      H.average.2 (by positivity) (by norm_num)) (by norm_num)

lemma tidal : |factorQ a b - 3| ≤ 1/40000 := by
  have hh := H.pos
  have hi := H.pos'
  rw [factorQ,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith only [H.small,H.big,H.product.1,H.product.2,
    H.denominator.1,H.denominator.2]

end Sides

end Kick

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
