module

public import ThreeBody.SpatialSpacingBalance

/-! # Removing the time weight from the angular momentum increment -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {P : ℝ} {d : ℕ → ℝ} {J H X : ℝ → E} {C A : E}

lemma ratio_time (hd : TimeLaw d P) (ht : Tendsto d atTop atTop) :
    Tendsto (fun n => d n/d (n+1)) atTop (𝓝 1) := by
  have hf := (step hd).div_atTop (ht.comp (tendsto_add_atTop_nat 1))
  have hh := hf.const_sub 1
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(ht.comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_gt_atTop (0:ℝ))] with n hn
  change 0 < d (n+1) at hn
  change 1-(d (n+1)-d n)/d (n+1) = _
  field_simp
  ring

lemma cubic (ht : Tendsto d atTop atTop) (hd : TimeLaw d P)
    (hj : Tendsto (fun t => t^2 • J t) atTop (𝓝 C)) :
    Tendsto (fun n => ((d (n+1))^3-(d n)^3) • J (d (n+1)))
      atTop (𝓝 ((P*3) • C)) := by
  have hr := ratio_time hd ht
  have hg := ((step hd).mul (((hr.const_add 1)).add (hr.pow 2))).smul
    (hj.comp (ht.comp (tendsto_add_atTop_nat 1)))
  rw [show (1:ℝ)+1+1^2=3 by norm_num] at hg
  apply hg.congr'
  filter_upwards [(ht.comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_gt_atTop (0:ℝ))] with n hn
  change 0 < d (n+1) at hn
  simp only [Function.comp_apply,smul_smul]
  congr 1
  field_simp
  ring

theorem increment_limit (ht : Tendsto d atTop atTop) (hm : StrictMono d) (hp : 0 < P)
    (hd : TimeLaw d P) (hj : Tendsto (fun t => t^2 • J t) atTop (𝓝 C))
    (hr : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (he : Tendsto (fun t => t^3 • deriv J t-H t) atTop (𝓝 0))
    (hx : ∀ t, HasDerivAt X (H t-A) t) (hX : Function.Periodic X P) :
    Tendsto (fun n => (d n)^3 • (J (d (n+1)) - J (d n))) atTop (𝓝 (P • A)) := by
  have hh := (sum_cubes ht hm hp hd hj hr he hx hX).sub (cubic ht hd hj)
  rw [smul_add,smul_smul,add_sub_cancel_left] at hh
  refine hh.congr fun n => ?_
  rw [sub_smul,smul_sub]
  abel

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
