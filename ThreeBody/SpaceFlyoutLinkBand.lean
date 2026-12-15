module

public import ThreeBody.SpaceFlyoutLinkTrial

/-! # Uniform energy control at every outer speed -/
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

lemma deviation (ht : 0 ≤ t) :
    |‖deriv (jacobi mass f) t‖ - p| ≤ 1/(70*p) := by
  have hd := (abs_norm_sub_norm_le _ _).trans (g.course ht)
  rwa [norm_smul_of_nonneg (zero_le_one.trans g.fast),Tilt.axis_norm,mul_one] at hd

lemma swift (ht : 0 ≤ t) :
    ‖deriv (jacobi mass f) t‖ ≤ 71/70*p := by
  have hi := g.fast
  have ht' := (abs_le.mp (g.deviation ht)).2
  have hj : 1/(70*p) ≤ 1/70 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [hi,hj,ht']

lemma flat_speed (ht : 0 ≤ t) :
    |‖deriv (jacobi mass f) t‖^2-p^2| ≤ 1/30 := by
  rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (show 0 ≤ ‖deriv (jacobi mass f) t‖+p from
    add_nonneg (norm_nonneg _) (zero_le_one.trans g.fast))]
  have hp : 0 < p := zero_lt_one.trans_le g.fast
  apply le_trans (b:=1/(70*p) * (71/70*p + p))
  · exact mul_le_mul (g.deviation ht) (add_le_add_left (g.swift ht) p)
      (by positivity) (by positivity)
  field_simp
  linarith only [hp]

lemma outside_band (ht : 0 ≤ t) : outside mass (f t) ∈ Icc (0:ℝ) (1/498) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (g.separated ht)
  have hx := div_le_div_of_nonneg_left (left_pos mass).le (by norm_num) h₁
  have hy := div_le_div_of_nonneg_left (right_pos mass).le (by norm_num) h₂
  unfold outside
  constructor
  · have := left_pos mass
    have := right_pos mass
    positivity
  exact (add_le_add hx hy).trans_eq (by rw [← add_div,Flyout.split])

lemma energy (ht : 0 ≤ t) : instant mass g.leg.e f t ∈ Icc (-(21/10)) (-(19/10)) := by
  have hk := pow_le_pow_left₀ (abs_nonneg _) g.small 2
  rw [sq_abs] at hk
  have hv := abs_le.mp (g.flat_speed ht)
  have hh := g.outside_band ht
  have hi := (g.outside_band le_rfl).2
  rw [g.run.position,outside] at hi
  have he : Tilt.external ≤ 2/498 := by
    norm_num [Flyout.left,Flyout.right,Tilt.mass,div_eq_mul_inv] at hi
    unfold Tilt.external
    simp only [div_eq_mul_inv,one_mul]
    linarith only [hi]
  rw [instant,Tilt.weight,Tilt.gravity,show innerMass mass = 1/2 by
    norm_num [innerMass,Tilt.mass],show g.leg.e =
      mass.energyOf initial (Tilt.velocity p k) from rfl,Tilt.energy]
  constructor <;> linarith only [hk,sq_nonneg k,hv.1,hv.2,hh.1,hh.2,he,Tilt.external_nonneg]

end Trial

end Slow

end Shooting
end Tidal

end ThreeBody.Space
