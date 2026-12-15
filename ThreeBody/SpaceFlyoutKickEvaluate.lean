module

public import ThreeBody.SpaceFlyoutKickError

/-! # Evaluation of the averaged invariant at both ends of the trajectory -/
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

lemma cancel (hr : 0 < R) :
    W + -(9/10)*adjustRate p R u/R^3 +
    3/25*((15/2-12*r^2+c - 3*u*a/R)/R^3 + (3*p*d/R-12*p*u*b/R^2)/R^3) =
    totalError p R u r W a b d c / R^3 := by
  rw [totalError,adjustment]
  field_simp
  ring

lemma main_limit (p : ℝ) {w : ℝ → ℝ} (hw : Tendsto w atTop atTop) :
    Tendsto (fun t => main p (w t)) atTop (𝓝 0) := by
  have h₁ := tendsto_const_nhds (x:=(1+3/(500*p^2))/2) (f:=atTop (α:=ℝ)) |>.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).comp hw)
  have h₂ := tendsto_const_nhds (x:=1/p^2) (f:=atTop (α:=ℝ)) |>.div_atTop
    ((tendsto_pow_atTop (by decide : 3 ≠ (0:ℕ))).comp hw)
  simpa only [main,sub_zero,mul_zero,Function.comp_def] using (h₁.sub h₂).const_mul (9/10/p)

lemma small {a b : ℝ → ℝ} {n : ℕ} (hn : n ≠ 0) (hb : Tendsto b atTop atTop)
    (K : ℝ) (ha : ∀ t ≥ 0, |a t| ≤ K) :
    Tendsto (fun t => a t / b t^n) atTop (𝓝 0) := by
  have hh := tendsto_const_nhds (x:=K) (f:=atTop (α:=ℝ)) |>.div_atTop
    ((tendsto_pow_atTop hn).comp hb)
  apply squeeze_zero_norm' _ hh
  filter_upwards [eventually_ge_atTop (0:ℝ),hb.eventually (eventually_gt_atTop 0)] with t ht hp
  simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (pow_nonneg hp.le n)]
  exact div_le_div_of_nonneg_right (ha t ht) (by positivity)

end Kick

open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

lemma balance_rate (ht : 0 ≤ t) :
    ∃ w, HasDerivAt (Kick.balance p f) w t ∧ ‖w‖ ≤ Kick.error p/clearance mass 2 f t^3 := by
  have ha : 0 < rho mass f t := g.far ht
  have hp := zero_lt_one.trans_le g.fast
  have hh := g.out_rate ht
  have he := ((g.signed_rate ht).add (main_rate hp ha hh)).add
    (((third_rate ha hh (g.first_law ht)).add
      (fourth_rate ha hh (g.second_law ht) p)).const_mul (3/25))
  rw [cancel ha] at he
  refine ⟨_,he,?_⟩
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < rho mass f t^3)]
  have hd := g.bounded ht
  have hx := adjust_bound g.fast (g.out_bound ht) (g.out_close ht)
    hd.first_bound hd.second_bound hd.second_diff
  apply le_trans (div_le_div_of_nonneg_right
    (total_bound (g.far_cubic ht) (g.rate_close ht) hd.error hx) (by positivity))
  exact div_le_div_of_nonneg_left (by unfold Kick.error; positivity)
    (pow_pos (g.tail.positive ht) _) (pow_le_pow_left₀ (g.tail.positive ht).le
      (sub_le_self _ (by norm_num)) 3)

lemma balance_limit : Tendsto (Kick.balance p f) atTop (𝓝 0) := by
  have hr : Tendsto (rho mass f) atTop atTop := tendsto_atTop_mono'
    atTop (Eventually.of_forall fun _ => sub_le_self _ (by norm_num : (0:ℝ)≤2)) g.tail.widen
  have hj : Tendsto (signed f) atTop (𝓝 0) := ((proj_cont 2).tendsto _).comp g.limit
  have hx := Kick.small (a:=A f) (by decide : 3 ≠ (0:ℕ)) hr 3
    (fun _ ht => (g.bounded ht).first_bound)
  have hy := Kick.small (a:=fun t => 3*p*B₂ f t) (by decide : 4 ≠ (0:ℕ)) hr |3*p|
    (fun _ ht => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (g.bounded ht).second_bound)
  unfold Kick.balance
  simpa only [add_zero,mul_zero] using
    ((hj.add (main_limit p hr)).add ((hx.add hy).const_mul (3/25)))

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
