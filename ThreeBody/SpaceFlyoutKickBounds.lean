module

public import ThreeBody.SpaceFlyoutKickEvaluate

/-! # A rational enclosure for the unique transverse velocity -/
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

namespace Chosen
variable (g : Chosen p k D f)
include g

theorem enclosure :
    |k*p + Kick.candidate p| ≤ Kick.error p / 491000 := by
  have hp := zero_lt_one.trans_le g.fast
  have hh := g.integrated (m:=Kick.balance p f)
    (show 0 < Kick.error p by unfold Kick.error; positivity)
    (fun _ ht => g.balance_rate ht) g.balance_limit le_rfl
  rw [zero_sub,norm_neg,Real.norm_eq_abs] at hh
  rw [←Kick.balance_zero g,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_right hh hp.le).trans
  field_simp
  exact le_rfl

theorem precision (hp : p ≤ 31) :
    |k + Kick.candidate p / p| ≤ 1/2500000000 := by
  have hv := zero_lt_one.trans_le g.fast
  rw [show k + Kick.candidate p / p = (k*p + Kick.candidate p)/p by field_simp,
    abs_div,abs_of_pos hv,div_le_iff₀ hv]
  apply g.enclosure.trans
  unfold Kick.error
  linarith only [mul_nonneg (sub_nonneg.mpr g.fast) (sub_nonneg.mpr hp),hp,g.fast]

end Chosen

namespace Kick

lemma estimate (h : Slow.selects p k) :
    |k*p + candidate p| ≤ error p / 491000 := by
  obtain ⟨_,_,hh⟩ := h
  exact hh.enclosure

theorem unit (h : Slow.selects 1 k) :
    -(18040031/10000000000000) < k ∧ k < -(18032046/10000000000000) := by
  have hh := estimate h
  norm_num [error,candidate,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem five (h : Slow.selects 5 k) :
    -(3601865/10000000000000) < k ∧ k < -(3599095/10000000000000) := by
  have hh := estimate h
  norm_num [error,candidate,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem distinct (h : Slow.selects 1 k) (h' : Slow.selects 5 l) : k < 5*l := by
  linarith only [(unit h).2,(five h').1]

end Kick

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
