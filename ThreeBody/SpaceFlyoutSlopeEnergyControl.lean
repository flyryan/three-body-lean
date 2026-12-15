module

public import ThreeBody.SpaceFlyoutSlopeShot

/-! # Collision-compatible inner speed estimate for all masses -/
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

lemma outward (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    A.pace p^2 ≤ ‖Flyout.offset M (deriv f t)‖^2 := by
  have hz : deriv (jacobi M f) t = Flyout.offset M (deriv f t) :=
    (Flyout.offset_deriv M ((g.physical ht).regular ho).2.1.hasDerivAt).deriv
  have hx := g.tail.speed t ht
  rw [radialSpeed,hz] at hx
  apply pow_le_pow_left₀ g.tail.pace.le
  exact hx.le.trans ((le_abs_self _).trans (Early.projection _ _ (g.leg.radius ht)))

lemma kinetic (ht : 0 ≤ t) :
    lengthAt f t * ‖pair (deriv f t)‖^2 ≤ 2*gm M := by
  have hm := inner_pos M
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
  · rw [←hz,zero_mul]; exact (mul_pos two_pos (gm_pos M)).le
  have ho := Ejection.outside_regular (g.tail.apart ht) hz
  have he := ((g.physical ht).regular ho).1
  rw [Masses.energyOf,Flyout.kinetic_identity] at he
  have hb := BoundedPair.binding_le M A.hd (g.apart ht)
  have hs := g.tail.room
  rw [show 2*binding M/(2*A.a) = A.budget by unfold Layout.budget; ring] at hs
  have hv := mul_le_mul_of_nonneg_left (g.outward ht ho) (outer_pos M).le
  have hi : innerMass M * ‖pair (deriv f t)‖^2 ≤ (2*binding M)/innerRadius (f t) := by
    rw [mul_div_assoc (outerMass M)] at hb
    rw [mul_div_assoc]
    linarith only [he,hb,hs,hv,A.paid,A.surplus]
  rw [binding_eq,div_eq_mul_inv] at hi
  have hh := (le_div_iff₀ hz).mp (show innerMass M * ‖pair (deriv f t)‖^2 ≤
    (2*(innerMass M*gm M))/lengthAt f t by rwa [div_eq_mul_inv])
  exact le_of_mul_le_mul_left (by linarith only [hh]) hm

lemma scaled_speed (ht : 0 ≤ t) :
    lengthAt f t * ‖pair (deriv f t)‖ ≤ 2*A.a*A.u := by
  have hl : lengthAt f t < 2*A.a := g.tail.short t ht
  have hg := gm_pos M
  have ha := A.ha
  have hu := A.hu
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2*A.a*A.u)
  rw [mul_pow,sq (lengthAt _ _),mul_assoc]
  apply (mul_le_mul_of_nonneg_left (g.kinetic ht) (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right hl.le (mul_pos two_pos hg).le).trans
  rw [←A.inner]
  exact le_of_eq (by ring)

lemma response_bound (ht : 0 ≤ t) : ‖response M f t‖ ≤
    32*(M.G*M.m₁*A.a/A.u) / clearance M (2*A.a) f t ^ 3 := by
  have hd := g.tail.positive ht
  have hg := M.grav
  have hm := M.h₁
  have hp := gm_pos M
  have ha := A.ha
  have hu := A.hu
  have hf := RadialPhase.field_estimate M hd (g.tail.clear ht)
  have hh : ‖Bounds.field M (f t)‖ ≤
      2*(M.G*M.m₁)*(2*A.a)/clearance M (2*A.a) f t ^ 3 :=
    hf.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g.tail.short _ ht).le
      (by positivity)) (by positivity))
  apply (RadialPhase.reaction_bound (gm_pos M) _ _ _).trans
  have hv := mul_le_mul_of_nonneg_left (g.scaled_speed ht)
    (by positivity : 0 ≤ 4/gm M)
  apply (mul_le_mul hv hh (norm_nonneg _) (by positivity)).trans
  rw [←A.inner]
  exact le_of_eq (by field_simp;ring)

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
