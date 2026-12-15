module

public import ThreeBody.SpaceFlyoutRadialEquation

/-! # Distance to a radial orbit with a fixed period and epoch -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
open Complex (I)

/-- Store the fixed phase together with the dynamical hypotheses. -/
structure Clock (M : Masses) (f : ℝ → Triple3) extends Frequency M f where
  zero : Tendsto (BoundedPair.turn f) atTop (𝓝 0)
  angle : ℝ
  error : Tracks 2 toFrequency.average (fun _ => Complex.exp ((angle:ℂ)*I))

lemma make_clock (H : Ejection.Journey M e D f) (i : Outcome D f)
    (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) :
    ∃ (g : Clock M f) (W : E), g.e = e ∧ g.D = D ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧ 0 < ‖W‖ ∧
      innerMass M*g.root^2 = outerMass M*‖W‖^2-2*e := by
  obtain ⟨l,he,hd⟩ := leg_of_outcome H i
  obtain ⟨G,hG,W,hW,hw,h⟩ := l.upgrade
  subst l
  obtain ⟨θ,hθ⟩ := G.phase_limit hz
  exact ⟨⟨G,hz,θ,hθ⟩,W,he,hd,hW,hw,by rwa [←he]⟩

/-- A denominator-free way of writing an absolute error O(t^(-4/3)).
The power three applies to the error in the observable, not the observable. -/
def Close {X : Type} [NormedAddCommGroup X] (F G : ℝ → X) :=
  Decay 4 (fun t => ‖F t - G t‖^3)

lemma Close.limit {X : Type} [NormedAddCommGroup X] {F G : ℝ → X} (h : Close F G) :
    Tendsto (fun t => F t - G t) atTop (𝓝 0) := by
  have hh := Decay.limit h (by decide)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds (pow_pos hε 3))] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : (3:ℕ) ≠ 0)).mp ht

namespace Clock
variable (g : Clock M f)

/-- The actual clock, not a rescaled time in a binary regularization. -/
def model := radial (gm M) g.root g.angle

lemma period : Function.Periodic g.model (2*π/g.periodRate) :=
  radial_periodic _ (gm_pos M) g.positive

lemma period_pos : 0 < 2*π/g.periodRate :=
  div_pos (mul_pos two_pos pi_pos) g.rate_pos

lemma error_decay : Decay 2 (phaseError g.toFrequency g.angle) :=
  Decay.norm g.error

theorem estimate : Close (lengthAt f) g.model := by
  have h := g.error_decay
  apply ((h.mul h).const_mul (116*g.axis^3)).dom
  filter_upwards [(h.limit (by decide)).eventually (gt_mem_nhds zero_lt_one)] with t ht
  have hi := g.distance_comparison g.angle t ht.le
  rw [sq (phaseError _ _ _)] at hi
  have hm : g.model t = g.axis * profile (g.periodRate*t+g.angle) := rfl
  rw [hm,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),Real.norm_eq_abs]
  exact hi.trans (le_abs_self _)

end Clock

theorem radial_escape (H : Ejection.Journey M e D f) (i : Outcome D f)
    (hs : ¬Detection.Hyperbolic M D f) :
    ∃ (l θ : ℝ) (W : E), 0 < l ∧ 0 < ‖W‖ ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      innerMass M*l^2 = outerMass M*‖W‖^2 - 2*e ∧
      Close (lengthAt f) (radial (gm M) l θ) := by
  obtain ⟨g,W,_,_,hW,hw,h⟩ := make_clock H i ((i.singular_iff H).mp hs).1
  exact ⟨g.root,g.angle,W,g.positive,hw,hW,h,g.estimate⟩

end RadialPhase
end Tidal

end ThreeBody.Space
