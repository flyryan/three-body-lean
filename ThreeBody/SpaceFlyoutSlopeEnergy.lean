module

public import ThreeBody.SpaceFlyoutSlopeGeometry

/-! # Launch energy with an independent out-of-plane velocity -/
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

def Bias (H : E) := ⟪axis,H⟫ = 0 ∧ ‖H‖ ≤ A.b/100

def zone (ξ : ℂ) := ‖ξ‖ ≤ A.margin

def outerBinding := M.binding A.points - A.budget

lemma outer_nonneg : 0 ≤ A.outerBinding := by
  have he : ‖A.points.2.2 - A.points.2.1‖ = A.a := A.inner_radius
  have hg := M.grav
  have ha := M.h₁
  have hb := M.h₂
  have hc := M.h₃
  unfold outerBinding Masses.binding budget binding
  rw [he]
  linarith only [show 0 ≤ M.G*M.m₁*M.m₂/‖A.points.2.1-A.points.1‖ by positivity,
    show 0 ≤ M.G*M.m₁*M.m₃/‖A.points.2.2-A.points.1‖ by positivity]

lemma small_velocity (hz : A.zone ξ) : ‖A.transverse ξ‖ ≤ A.u/100 := by
  rw [A.transverse_norm,div_le_iff₀ A.ha]
  exact hz.trans (by unfold margin; apply le_of_eq;ring)

lemma transverse_budget (hz : A.zone ξ) :
    innerMass M * ‖A.transverse ξ‖^2 ≤ A.budget/10000 := by
  rw [A.price]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (A.small_velocity hz) 2) (inner_pos M).le]

lemma bias_budget (hH : A.Bias H) :
    outerMass M * ‖H‖^2 ≤ A.budget/40000 := by
  rw [A.price']
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hH.2 2)
    (outer_pos M).le]

lemma launch_energy (hH : A.Bias H) (p : ℝ) (ξ : ℂ) :
    M.energyOf A.points (A.launch p H ξ) =
      (innerMass M * ‖A.transverse ξ‖^2 + outerMass M * (p^2 + ‖H‖^2))/2 -
        A.budget - A.outerBinding := by
  rw [Masses.energyOf,Flyout.kinetic_identity,A.v0,A.u0,norm_add_sq_real,real_inner_smul_left,
    norm_smul,Real.norm_eq_abs,axis_norm,mul_one,sq_abs,hH.1,outerBinding]
  ring

lemma launch_bound (hH : A.Bias H) (hz : A.zone ξ) (p : ℝ) :
    M.energyOf A.points (A.launch p H ξ) < outerMass M * p^2/2 - 3*A.budget/4 := by
  rw [A.launch_energy hH]
  linarith only [A.bias_budget hH,A.transverse_budget hz,A.surplus,A.outer_nonneg]

def demand (e : ℝ) (H : E) (ξ : ℂ) :=
  (2*(e+A.budget+A.outerBinding) - innerMass M * ‖A.transverse ξ‖^2 -
    outerMass M * ‖H‖^2) / outerMass M

def speed (e : ℝ) (H : E) (ξ : ℂ) := max A.b (√(A.demand e H ξ))

lemma speed_min (e : ℝ) (H : E) (ξ : ℂ) : A.b ≤ A.speed e H ξ := le_max_left _ _

lemma prescribed (he : -(A.budget/2) ≤ e) (hH : A.Bias H) (hz : A.zone ξ) :
    M.energyOf A.points (A.launch (A.speed e H ξ) H ξ) = e := by
  have hm := outer_pos M
  have hh : A.b^2 ≤ A.demand e H ξ := by
    rw [demand,le_div_iff₀ hm]
    linarith only [A.bias_budget hH,A.transverse_budget hz,A.surplus,A.outer_nonneg,he,A.price']
  have hb : A.b ≤ √(A.demand e H ξ) := Real.le_sqrt_of_sq_le hh
  rw [A.launch_energy hH,speed,max_eq_right hb,Real.sq_sqrt ((sq_nonneg _).trans hh),
    demand,mul_add,mul_div_cancel₀ _ hm.ne']
  ring

lemma speed_cont (e : ℝ) (hc : Continuous τ) : Continuous (fun ξ => A.speed e (τ ξ) ξ) := by
  have h := cross_cont
  unfold speed demand transverse
  fun_prop

lemma launch_cont (hc : Continuous F) (hh : Continuous τ) :
    Continuous (fun ξ => A.launch (F ξ) (τ ξ) ξ) :=
  place_cont M (cross_cont.const_smul A.a⁻¹) ((hc.smul continuous_const).add hh)

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
