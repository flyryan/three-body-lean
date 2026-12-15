module

public import ThreeBody.SpaceFlyoutShiftAll

/-! # Integrated angular drift, including finite binary passages -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
open Tilt Tilt.Kick RadialPhase
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)

namespace Cost
variable (g : Trial p k D f)
include g

lemma lower (ht : 0 ≤ t) : 99/100*p ≤ radialSpeed mass f t :=
  (fast_pace g.fast).trans (g.tail.speed t ht).le

lemma over {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {m : ℝ → X}
    (ha : 0 < a) (H : ∀ t ≥ 0, ∃ w, HasDerivAt m w t ∧ ‖w‖ ≤ a / clearance mass 2 f t ^ 3)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖m t - m s‖ ≤ a/((99/50*p)*clearance mass 2 f s^2) := by
  have hp := zero_lt_one.trans_le g.fast
  let b := 99/50*p
  let W := fun z => a/(b*clearance mass 2 f z^2)
  have hb : 0 < b := by unfold b;positivity
  have h : ‖m t - m s‖ ≤ W s - W t := by
    apply displacement ht
    intro u hu
    have hx := hs.trans hu.1
    have hy := g.tail.positive hx
    have Hc := g.tail.clear_rate g.run.flight hx
    obtain ⟨w,hw,he⟩ := H u hx
    refine ⟨w,-(2*a*radialSpeed mass f u/(b*clearance mass 2 f u^3)),hw,?_,?_⟩
    · convert! (hasDerivAt_const u a).div ((Hc.pow 2).const_mul b) (by dsimp; positivity) using 1
      dsimp
      field_simp
      ring
    rw [neg_neg]
    refine he.trans ?_
    field_simp
    unfold b
    linarith only [lower g hx]
  exact h.trans (sub_le_self _ (show 0 ≤ W t by
    have := g.tail.positive (hs.trans ht);unfold W;positivity))

lemma perturb (ht : 0 ≤ t) :
    ‖Bounds.field mass (f t)‖ ≤ (11/5)/clearance mass 2 f t^3 := by
  have hb := g.tail.positive ht
  apply (RadialPhase.field_estimate mass hb (g.tail.clear ht)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 2*(1*1)*‖pair (f t)‖ ≤ _
  linarith only [show ‖pair (f t)‖ ≤ 11/10 from g.short ht]

lemma torque_size (ht : 0 ≤ t) :
    ‖moment (pair (f t)) (Bounds.field mass (f t))‖ ≤
      (121/50)/clearance mass 2 f t^3 := by
  apply (moment_le _ _).trans
  exact (mul_le_mul (g.short ht) (perturb g ht) (norm_nonneg _) (by norm_num)).trans
    (by apply le_of_eq;ring)

lemma change (hs : 0 ≤ s) (ht : s ≤ t) :
    |signed f t - signed f s| ≤ (121/50)/((99/50*p)*clearance mass 2 f s^2) := by
  have h₀ := over g (by norm_num : (0:ℝ)<121/50)
    (m:=BoundedPair.turn f) (fun u hu => ⟨_,BoundedPair.turn_rate g.run.flight (g.tail.future hu)
      (g.tail.apart hu),torque_size g hu⟩) hs ht
  exact (Slow.component (BoundedPair.turn f t - BoundedPair.turn f s)).trans h₀

lemma launch (ht : 0 ≤ t) : |signed f t-k| ≤ 1/(200000*p) := by
  have h₀ := change g le_rfl ht
  rw [g.at_launch,clearance,initial_radius g.run] at h₀
  have hp := g.fast
  apply h₀.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hp]

theorem finish : |target p k-k| ≤ 1/(200000*p) := by
  apply le_of_tendsto (g.signed_limit.sub_const k).abs
  filter_upwards [eventually_ge_atTop 0] with t ht using launch g ht

theorem contact (ht : 0 ≤ t) (hz : lengthAt f t = 0) :
    |k| ≤ 1/(200000*p) := by
  have he := launch g ht
  rw [signed,BoundedPair.turn_zero hz] at he
  simpa using he

end Cost

end Tidal.Shooting.Shift

end ThreeBody.Space
