module

public import ThreeBody.SpaceFlyoutLinkUnique

/-! # The final spin can always be estimated from a sufficiently late ordinary sample -/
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
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

namespace Trial
variable (g : Trial p k D f)
include g

lemma initial_error : |target p k - k| ≤ 1/50000 := by
  have hd := g.uncertainty le_rfl
  rw [g.at_launch,clearance,Tilt.initial_radius g.run] at hd
  apply hd.trans
  rw [div_le_div_iff₀ (mul_pos g.tail.pace (by norm_num)) (by norm_num)]
  linarith only [Tilt.pace_min g.fast]

lemma ordinary_late : ∀ᶠ t in atTop, Sundman.ordinary (f t) := by
  by_cases h : target p k = 0
  · have he := g.initial_error
    rw [h,zero_sub,abs_neg] at he
    have hg : Tilt.Chosen p k D f :=
      ⟨g.run,g.fast,he.trans_lt (by norm_num),g.hit_iff.mp h⟩
    exact (eventually_ge_atTop (0:ℝ)).mono fun t ht => hg.never ht
  filter_upwards [g.signed_limit.eventually (eventually_ne_nhds h),eventually_ge_atTop 0] with t ht hn
  apply Ejection.outside_regular (g.tail.apart hn)
  apply norm_pos_iff.mpr
  intro ha
  apply ht
  change pair (f t) = 0 at ha
  rw [signed,BoundedPair.turn,spin,ha]
  simp [moment]

omit g in
lemma observer (t : ℝ) :
    ‖Detection.observer mass (f t)‖^2 = 4*(rho mass f t)^2 := by
  rw [Detection.observer_eq,norm_smul,rho]
  norm_num [Real.norm_eq_abs,Tilt.mass]
  ring

lemma large_late (hd : 0 < d) : ∀ᶠ t in atTop, 80 < d*‖Detection.observer mass (f t)‖^2 := by
  filter_upwards [eventually_gt_atTop (80/d/Tilt.pace p),eventually_ge_atTop 0] with t ht hn
  have hg := g.tail.grows t hn
  rw [Tilt.initial_radius g.run] at hg
  have hh := (div_lt_iff₀ g.tail.pace).mp ht
  rw [observer,mul_comm d,← div_lt_iff₀ hd]
  have hp := mul_nonneg g.tail.pace.le hn
  nlinarith only [hh,hg,hp]

theorem accurate (ht : 0 ≤ t) (hd : 0 < d) (hh : 80 < d*‖Detection.observer mass (f t)‖^2) :
    |target p k - signed f t| < d := by
  apply (g.uncertainty ht).trans_lt
  rw [observer] at hh
  have hr := g.clear ht
  rw [clearance] at hr
  rw [div_lt_iff₀ (mul_pos g.tail.pace (sq_pos_of_pos (g.tail.positive ht)))]
  have hm : 4*(rho mass f t)^2 < 20*(Tilt.pace p * clearance mass 2 f t ^2) := by
    have h₁ := mul_le_mul_of_nonneg_right (Tilt.pace_min g.fast) (sq_nonneg (clearance mass 2 f t))
    rw [clearance] at h₁ ⊢
    nlinarith only [hr,h₁]
  linarith only [hh,mul_lt_mul_of_pos_left hm hd]

end Trial

end Slow

end Shooting
end Tidal

end ThreeBody.Space
