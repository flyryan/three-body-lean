module

public import ThreeBody.SpaceFlyoutKickVirial

/-! # Small error of the averaged torque even inside a close pass -/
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
namespace Data
variable (H : Data r j d h F W)
include H

lemma weight_bound : |weight r j| ≤ 27/10 := by
  have h₁ := H.positive
  rw [weight,abs_of_nonneg (by positivity)]
  have hh := abs_le.mp H.spin
  linarith only [sq_le_sq' hh.1 hh.2,H.extent,pow_le_pow_left₀ h₁.le H.extent 2]

lemma first_bound : |first r j d| ≤ 3 := by
  rw [first,abs_mul]
  exact (mul_le_mul H.weight_bound H.pair (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma second_bound : |second r| ≤ 1 := by
  have hh := H.positive
  rw [second,abs_of_nonneg (by positivity)]
  linarith only [pow_le_pow_left₀ hh.le H.extent 4,pow_le_pow_left₀ hh.le H.extent 3]

lemma j_square : j^2 ≤ (1/200000:ℝ)^2 :=
  sq_le_sq' (abs_le.mp H.spin).1 (abs_le.mp H.spin).2

lemma second_diff : |two r j d - first r j d| ≤ 1/10000000000 := by
  rw [two,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 5/8*j^2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left H.j_square (by norm_num : (0:ℝ) ≤ 5/8))
    H.pair (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma error : |defect r j d h F W| ≤ 7/100000 := by
  have hr := H.positive
  have ha : |6*r^2+5*r| ≤ 13 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [H.extent,pow_le_pow_left₀ hr.le H.extent 2]
  have hb : |5/4*h-2| ≤ 5 := by
    have hw := abs_le.mp H.drift
    rw [abs_le]
    constructor <;> linarith only [hw.1,hw.2]
  have h₁ := mul_le_mul H.drift ha (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hb H.j_square (sq_nonneg _) (by norm_num)
  have h₃ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left H.spin
      (by norm_num : (0:ℝ) ≤ 5/4)) H.torque (abs_nonneg _) (by norm_num))
    H.pair (abs_nonneg _) (by norm_num)
  have h₄ := mul_le_mul H.weight_bound H.effect (abs_nonneg _) (by norm_num)
  unfold defect
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
  apply le_trans (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _))
  simp only [abs_mul,abs_of_nonneg (sq_nonneg j),abs_of_pos (by norm_num : (0:ℝ) < 5/4)]
  linarith only [h₁,h₂,h₃,h₄]

end Data
end Kick

open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

lemma bounded (ht : 0 ≤ t) :
    Data (lengthAt f t) (signed f t) (pairing f t) (instant mass g.leg.e f t)
      (Detection.effect mass f t) (drive (f t)) :=
  ⟨g.positive ht,g.middle ht,(g.spin_norm ht) ▸ g.tiny_spin ht,
    (Slow.of_chosen g).radial ht,g.near_energy ht,g.effect_small ht,g.torque_small ht⟩

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
