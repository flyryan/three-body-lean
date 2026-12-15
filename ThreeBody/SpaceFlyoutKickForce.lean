module

public import ThreeBody.SpaceFlyoutKickIntegrate

/-! # Uniform torque, force and spin bounds in physical time -/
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

lemma middle (ht : 0 ≤ t) : ‖pair (f t)‖ ≤ 11/10 := (Slow.of_chosen g).short ht

lemma product (ht : 0 ≤ t) :
    ‖pair (f t)‖ * ‖pair (deriv f t)‖ ≤ 11/10 := by
  have ha := (Slow.of_chosen g).moderate ht
  rwa [Slow.impulse,norm_smul_of_nonneg (g.positive ht).le] at ha

lemma perturb (ht : 0 ≤ t) :
    ‖Bounds.field mass (f t)‖ ≤ (11/5)/clearance mass 2 f t^3 := by
  have hb := g.tail.positive ht
  apply (RadialPhase.field_estimate mass hb (g.tail.clear ht)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 2*(1*1)*‖pair (f t)‖ ≤ _
  linarith only [g.middle ht]

lemma torque_size (ht : 0 ≤ t) :
    ‖moment (pair (f t)) (Bounds.field mass (f t))‖ ≤
      (121/50)/clearance mass 2 f t^3 := by
  apply (moment_le _ _).trans
  exact (mul_le_mul (g.middle ht) (g.perturb ht) (norm_nonneg _) (by norm_num)).trans
    (by apply le_of_eq;ring)

lemma tiny_spin (ht : 0 ≤ t) : ‖BoundedPair.turn f t‖ ≤ 1/200000 := by
  have h := g.integrated (by norm_num : (0:ℝ)<121/50)
    (fun u hu => ⟨_,BoundedPair.turn_rate g.run.flight (g.future hu)
      (g.tail.apart hu),g.torque_size hu⟩) g.limit ht
  rw [zero_sub,norm_neg] at h
  apply h.trans
  rw [div_le_iff₀ (by have := g.fast;positivity)]
  linarith only [g.fast]

lemma tiny_k : |k| ≤ 1/200000 := by
  simpa only [g.spin_norm le_rfl,(Slow.of_chosen g).at_launch] using g.tiny_spin le_rfl

lemma torque_small (ht : 0 ≤ t) : |drive (f t)| ≤ 1/40000000 := by
  apply (Slow.component _).trans
  apply (g.torque_size ht).trans
  rw [div_le_iff₀ (by have := g.tail.positive ht;positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 498) (g.clear ht) 3]

lemma effect_small (ht : 0 ≤ t) : |Detection.effect mass f t| ≤ 1/40000000 := by
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul (g.middle ht) (g.perturb ht) (norm_nonneg _) (by norm_num)).trans
  rw [←mul_div_assoc,div_le_iff₀ (by have := g.tail.positive ht;positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 498) (g.clear ht) 3]

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
