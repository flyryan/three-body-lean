module

public import ThreeBody.SpaceFlyoutRadialArgument

/-! # A time correction and its rate, uniform at collisions -/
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

def phasor (a : ℝ) := Complex.exp ((a:ℂ)*I)

lemma phasor_norm (a : ℝ) : ‖phasor a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

lemma phasor_add (a b : ℝ) : phasor (a+b) = phasor a * phasor b := by
  simp only [phasor,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma phasor_cancel (a : ℝ) : phasor a * phasor (-a) = 1 := by
  rw [←phasor_add,add_neg_cancel,phasor,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

namespace Clock
variable (g : Clock M f)

def localPhase (t : ℝ) := g.average t * phasor (-g.angle)
def localRate (t : ℝ) := g.change t * phasor (-g.angle)
def correction (t : ℝ) := offsetAngle (g.localPhase t)
def slopeError (t : ℝ) := offsetRate (g.localPhase t) (g.localRate t)

lemma local_norm (t : ℝ) : ‖g.localPhase t‖ = ‖g.average t‖ := by
  rw [localPhase,norm_mul,phasor_norm,mul_one]

lemma local_decay : Tracks 2 g.localPhase (fun _ => 1) := by
  apply Decay.dom g.error
  filter_upwards with t
  rw [localPhase,←phasor_cancel g.angle,←sub_mul,norm_mul,phasor_norm,mul_one]
  exact le_rfl

lemma local_window :
    ∀ᶠ t in atTop, 1/2 ≤ (g.localPhase t).re ∧ ‖g.localPhase t‖ ≤ 2 := by
  have h := g.local_decay.limit (by decide)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  rw [Complex.one_re] at hr
  have hn := h.norm
  rw [norm_one] at hn
  exact (hr.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
    (hn.eventually (ge_mem_nhds one_lt_two))

lemma correction_decay : Decay 2 g.correction := by
  apply ((Decay.norm g.local_decay).const_mul 2).dom
  filter_upwards [g.local_window] with t ht
  rw [Real.norm_eq_abs]
  exact (offset_small ht.1).trans (le_abs_self _)

lemma slope_decay : Decay 3 g.slopeError := by
  apply (g.change_bound.norm.const_mul 16).dom
  filter_upwards [g.local_window] with t ht
  rw [Real.norm_eq_abs]
  have ho := offset_slow (g.localRate t) ht.1 ht.2
  rw [localRate,norm_mul,phasor_norm,mul_one] at ho
  exact ho.trans (le_abs_self _)

lemma correction_derivative :
    ∀ᶠ t in atTop, HasDerivAt g.correction (g.slopeError t) t := by
  filter_upwards [g.local_window,eventually_gt_atTop g.T] with t ht hT
  have hi : HasDerivAt g.localPhase (g.localRate t) t :=
    (g.average_rate hT).mul_const _
  exact offset_deriv (lt_of_lt_of_le (by norm_num) ht.1) hi

end Clock

end RadialPhase
end Tidal

end ThreeBody.Space
