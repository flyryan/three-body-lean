module

public import ThreeBody.SpaceFlyoutSlopeEnergy

/-! # The entire two-dimensional disc escapes at once -/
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

namespace Layout

variable (A : Layout M)

lemma initial_rate (h : MaximalFlight M A.points (A.launch p H ξ) D f) :
    deriv (jacobi M f) 0 = p • axis + H :=
  (Flyout.offset_deriv M h.velocity).deriv.trans (A.v0 _ _ _)

lemma outward (h : MaximalFlight M A.points (A.launch p H ξ) D f)
    (hH : A.Bias H) : radialSpeed M f 0 = p := by
  rw [radialSpeed,A.initial_rate h,jacobi,h.position,Early.outward,
    A.outer_radius,A.y0,real_inner_smul_left,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,axis_norm,hH.1]
  have hR := A.hR
  field_simp
  simp

lemma initial_room (h : MaximalFlight M A.points (A.launch p H ξ) D f) :
    clearance M (2*A.a) f 0 = A.d := by
  rw [clearance,rho,h.position,A.outer_radius,R,add_sub_cancel_right]

lemma opens (h : MaximalFlight M A.points (A.launch p H ξ) D f)
    (hp : A.b ≤ p) (hH : A.Bias H) (hz : A.zone ξ) :
    Opening M (M.energyOf A.points (A.launch p H ξ)) (2*A.a) f 0 := by
  have hb : binding M/(2*A.a) = A.budget/2 := by unfold budget;ring
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · rw [h.position,A.inner_radius]; linarith only [A.ha]
  · rw [A.initial_room h];exact A.hd
  · rw [A.outward h hH];exact A.hb.trans_le hp
  · rw [A.initial_room h,A.outward h hH];exact A.small hp
  rw [Ejection.reserve,A.initial_room h,A.outward h hH,hb,mul_div_assoc 2]
  linarith only [A.paid,A.surplus,A.launch_bound hH hz p]

lemma departure (h : MaximalFlight M A.points (A.launch p H ξ) D f)
    (hp : A.b ≤ p) (hH : A.Bias H) (hz : A.zone ξ) :
    Tail M (M.energyOf A.points (A.launch p H ξ)) (2*A.a) D f 0 (A.pace p) := by
  obtain ⟨v,hv,ht⟩ := (A.opens h hp hH hz).departure (Ejection.journey h) h.flight.origin
  have he : A.pace p = v := by
    apply (sq_eq_sq₀ (A.positive hp).le ht.pace.le).mp
    rw [A.pace_sq hp,hv,Ejection.reserve,A.outward h hH,A.initial_room h]
  rwa [he]

lemma weak' : 1000000 * (M.G*M.m₁*A.a) ≤ A.u * (A.b*A.d^2) := by
  have h := A.weak
  rw [div_le_div_iff₀ (mul_pos A.hb (sq_pos_of_pos A.hd)) (by norm_num),div_mul_eq_mul_div,
    div_le_iff₀ A.hu] at h
  linarith only [h]

lemma affordable :
    angularCost M (2*A.a) (A.b/2) / (‖Flyout.offset M A.points‖ - 2*A.a)^2 < A.margin/2 := by
  rw [A.outer_radius,R,add_sub_cancel_right,angularCost,div_div_eq_mul_div]
  have ha := A.ha
  have hb := A.hb
  have hd := A.hd
  have hu := A.hu
  unfold margin
  field_simp
  linarith only [A.weak',mul_pos (mul_pos hu hb) (sq_pos_of_pos hd)]

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
