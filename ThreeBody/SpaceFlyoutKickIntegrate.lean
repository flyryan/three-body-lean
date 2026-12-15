module

public import ThreeBody.SpaceFlyoutLinkUnique
public import ThreeBody.SpaceFlyoutSlopeConserve

/-! # Finite and infinite impulse from a cubic force estimate -/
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
open BoundedPair (turn)
variable {R u F W j' : ℝ}

namespace Kick

lemma fast_pace (hp : 1 ≤ p) : 99/100*p ≤ pace p := by
  apply le_of_sq_le_sq _ (pace_min hp |>.trans' (by norm_num))
  rw [pace_sq hp]
  nlinarith only [hp]

lemma central : gm mass = 2 := by norm_num [gm,mass]

end Kick

open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

lemma out_rate (ht : 0 ≤ t) :
    HasDerivAt (rho mass f) (radialSpeed mass f t) t :=
  BoundedPair.outer_rate (g.physical ht) (g.tail.apart ht) (g.far ht)

lemma out_lower (ht : 0 ≤ t) : 99/100*p ≤ radialSpeed mass f t :=
  (fast_pace g.fast).trans (g.tail.speed t ht).le

lemma out_bound (ht : 0 ≤ t) : 500 ≤ rho mass f t :=
  le_trans (le_add_of_nonneg_right (by have := g.fast;positivity)) (g.growth ht)

lemma cubic {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {m : ℝ → X}
    (ha : 0 < a) (H : ∀ t ≥ 0, ∃ w, HasDerivAt m w t ∧ ‖w‖ ≤ a / clearance mass 2 f t ^ 3)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖m t - m s‖ ≤ a/(491000*p) := by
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
    linarith only [g.out_lower hx]
  apply h.trans ((sub_le_self _ (show 0 ≤ W t by
    have := g.tail.positive (hs.trans ht);unfold W;positivity)).trans _)
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 498) (g.clear hs) 2
  unfold b
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,hp]

lemma integrated {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {m : ℝ → X} {v : X}
    (ha : 0 < a) (H : ∀ t ≥ 0, ∃ w, HasDerivAt m w t ∧ ‖w‖ ≤ a / clearance mass 2 f t ^ 3)
    (hl : Tendsto m atTop (𝓝 v)) (hs : 0 ≤ s) :
    ‖v - m s‖ ≤ a/(491000*p) :=
  le_of_tendsto (hl.sub_const _).norm
    ((eventually_ge_atTop s).mono fun _ ht => g.cubic ha H hs ht)

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
