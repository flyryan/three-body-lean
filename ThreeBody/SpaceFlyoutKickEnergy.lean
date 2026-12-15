module

public import ThreeBody.SpaceFlyoutKickForce

/-! # Controlling changes of the inner binding energy and eccentricity vector -/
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
open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

lemma open_energy : instant mass g.leg.e f 0 = k^2/2 - 2 := by
  rw [RadialPhase.instant_eq (g.leg.physical (t:=0) le_rfl) g.ordinary_at_zero,g.run.position,
    g.run.velocity.deriv,specific,initial_pair,velocity_pair,norm_smul,normal_norm,
    base_norm,central,Real.norm_eq_abs,mul_one,sq_abs,div_one]

lemma binding_shift (ht : 0 ≤ t) :
    |instant mass g.leg.e f t - instant mass g.leg.e f 0| ≤ 1/220000 := by
  suffices hh : ‖instant mass g.leg.e f t - instant mass g.leg.e f 0‖ ≤
      (11/5)/(491000*p) by
    rw [Real.norm_eq_abs] at hh
    apply hh.trans
    rw [div_le_iff₀ (by have := g.fast;positivity)]
    linarith only [g.fast]
  apply g.cubic (m:=instant mass g.leg.e f) (by norm_num) _ le_rfl ht
  intro u hu
  refine ⟨_,Slow.energy_rate g.run.flight (g.future hu) (g.never hu),?_⟩
  rw [Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  have hh := g.tail.positive hu
  apply (mul_le_mul_of_nonneg_left (RadialPhase.field_estimate mass hh
    (g.tail.clear hu)) (norm_nonneg _)).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show mass.G*mass.m₁ = 1 by norm_num [mass]]
  linarith only [g.product hu]

lemma near_energy (ht : 0 ≤ t) :
    |instant mass g.leg.e f t + 2| ≤ 1/200000 := by
  have he := abs_le.mp (g.binding_shift ht)
  rw [g.open_energy] at he
  have hk := abs_le.mp g.tiny_k
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,sq_nonneg k,sq_le_sq' hk.1 hk.2]

lemma change (ht : 0 ≤ t) :
    ‖lenz mass f t - lenz mass f 0‖ ≤ 1/101000 := by
  apply le_trans (b:=(121/25)/(491000*p)) _ (by
    rw [div_le_iff₀ (by have := g.fast;positivity)];linarith only [g.fast])
  apply g.cubic (m:=lenz mass f) (by norm_num) _ le_rfl ht
  intro u hu
  refine ⟨_,g.rates hu,?_⟩
  apply (RadialPhase.reaction_bound (gm_pos mass) _ _ _).trans
  rw [central]
  have hb := mul_le_mul_of_nonneg_left (g.product hu) (by norm_num : (0:ℝ) ≤ 4/2)
  exact (mul_le_mul hb (g.perturb hu) (norm_nonneg _) (by norm_num)).trans
    (by apply le_of_eq;ring)

lemma close_lenz (ht : 0 ≤ t) : ‖lenz mass f t + base‖ ≤ 1/100000 := by
  have h : ‖lenz mass f 0 + base‖ ≤ 1/100000000 := by
    rw [g.start_vector,show (k^2/2-1) • base + base = (k^2/2) • base by module,
      norm_smul_of_nonneg (by positivity),base_norm]
    have he := abs_le.mp g.tiny_k
    linarith only [sq_le_sq' he.1 he.2]
  rw [show lenz mass f t + base =
    (lenz mass f t - lenz mass f 0) + (lenz mass f 0 + base) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (g.change ht) h).trans (by norm_num))

lemma close_base (ht : 0 ≤ t) :
    ‖pair (f t) - lengthAt f t • base‖ ≤ 14/1000000 := by
  have he := g.leg.vector_dist (t:=t) ht
  rw [central] at he
  have hb := mul_le_mul (g.product ht) (g.tiny_spin ht) (norm_nonneg _) (by norm_num)
  have hr : lengthAt f t ≤ 11/10 := g.middle ht
  rw [show pair (f t) - lengthAt f t • base =
    pair (f t) + lengthAt f t • lenz mass f t -
      lengthAt f t • (lenz mass f t + base) by module]
  apply (norm_sub_le _ _).trans
  rw [he,norm_smul_of_nonneg (g.positive ht).le]
  have hx := mul_le_mul hr (g.close_lenz ht) (norm_nonneg _) (by norm_num)
  change lengthAt f t * _ * _ ≤ _ at hb
  linarith only [hb,hx]

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
