module

public import ThreeBody.SpaceFlyoutSlopeTorque

/-! # The full three-dimensional torque compared to one signed component -/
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
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

namespace Shot

variable {A : Layout M} (g : Shot A p H ξ D f)
include g

lemma narrow (ht : 0 ≤ t) (hi : lengthAt f t ≤ 20/A.u * ‖BoundedPair.turn f t‖) :
    ‖drive M (f t)‖ ≤ 80*(M.G*M.m₁*A.a/A.u) /
      clearance M (2*A.a) f t ^ 3 * ‖BoundedPair.turn f t‖ := by
  have hi' : 0 ≤ lengthAt f t := norm_nonneg _
  have hb : lengthAt f t ≤ 2*A.a := (g.tail.short t ht).le
  have hm := mul_le_mul hb hi hi' (mul_pos two_pos A.ha).le
  have hh := M.grav
  have hl := M.h₁
  have hd := g.tail.positive ht
  apply (BoundedPair.torque_bound M hd (g.tail.clear ht)
    (show innerRadius (f t) ≤ lengthAt f t from le_rfl)).trans
  rw [sq (lengthAt f t)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*(M.G*M.m₁))) (by positivity)).trans
    (by apply le_of_eq;ring)

/-- Small projected adverse torque alone would not suffice here. The
estimate controls the *norm* of the full spin derivative, even when
the signed component of spin passes through zero. -/
theorem adverse (ht : 0 ≤ t) :
    ‖drive M (f t)‖ ≤ 2 * drive M (f t) 2 +
      240*(M.G*M.m₁*A.a/A.u) / clearance M (2*A.a) f t ^ 3 * ‖BoundedPair.turn f t‖ := by
  have hh := M.grav
  have hl := M.h₁
  have ha := A.ha
  have hu := A.hu
  have hd := g.tail.positive ht
  rcases le_or_gt (lengthAt f t) (20/A.u * ‖BoundedPair.turn f t‖) with hi|hi
  · have hx := (abs_le.mp (component (drive M (f t)) 2)).1
    have he : 240*(M.G*M.m₁*A.a/A.u) / clearance M (2*A.a) f t ^ 3 * ‖BoundedPair.turn f t‖ =
        3*(80*(M.G*M.m₁*A.a/A.u) / clearance M (2*A.a) f t ^ 3 * ‖BoundedPair.turn f t‖) := by ring
    rw [he]
    linarith only [hx,g.narrow ht hi]
  exact (g.cone ht (lt_of_le_of_lt (by positivity) hi) hi.le).2.trans
    (le_add_of_nonneg_right (by positivity))

lemma tax (ht : 0 ≤ t) :
    240*(M.G*M.m₁*A.a/A.u) / (2*A.pace p*clearance M (2*A.a) f t ^ 2) ≤ 1/1000 := by
  have hp := g.tail.pace
  have hd := g.tail.positive ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have ht' := mul_le_mul (A.cover g.fast)
    (pow_le_pow_left₀ A.hd.le (g.room ht) 2) (by positivity) hp.le
  have hw := A.weak
  rw [div_le_div_iff₀ (mul_pos A.hb (sq_pos_of_pos A.hd)) (by norm_num)] at hw
  linarith only [ht',hw,mul_pos A.hb (sq_pos_of_pos A.hd)]

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
