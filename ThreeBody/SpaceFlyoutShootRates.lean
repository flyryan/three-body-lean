module

public import ThreeBody.SpaceFlyoutShootIVT

/-! # Control of radial and angular speeds at every future instant -/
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

namespace Chosen

variable (g : Chosen p k D f)
include g

lemma far (ht : 0 ≤ t) : 0 < ‖jacobi mass f t‖ :=
  g.tail.pos.trans (sub_pos.mp (g.tail.positive ht))

lemma rapid (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    pace p^2 ≤ ‖Flyout.offset mass (deriv f t)‖^2 := by
  have hz : deriv (jacobi mass f) t = Flyout.offset mass (deriv f t) :=
    (Flyout.offset_deriv mass ((g.physical ht).regular ho).2.1.hasDerivAt).deriv
  have hx := g.tail.speed t ht
  rw [radialSpeed,hz] at hx
  apply pow_le_pow_left₀ g.tail.pace.le
  exact hx.le.trans ((le_abs_self _).trans (Early.projection _ _ (g.far ht)))

lemma kinetic (ht : 0 ≤ t) : lengthAt f t * ‖pair (deriv f t)‖^2 ≤ 4 := by
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
  · rw [←hz];norm_num
  have ho := Ejection.outside_regular (g.tail.apart ht) hz
  have he := ((g.physical ht).regular ho).1
  rw [Masses.energyOf,Flyout.kinetic_identity,weight] at he
  have he' := g.tail.room
  have hb := BoundedPair.binding_le mass (by norm_num : (0:ℝ) < 498) (g.separation ht)
  have hm : innerMass mass = 1/2 := by norm_num [innerMass,mass]
  have hg : BoundedPair.binding mass = 1 := by norm_num [BoundedPair.binding,mass]
  rw [hm] at he
  rw [hg,weight] at he'
  rw [hg,weight,gravity] at hb
  have hv : ‖pair (deriv f t)‖^2 ≤ 4 / innerRadius (f t) := by
    rw [div_eq_mul_one_div]
    linarith only [he,he',hb,g.rapid ht ho]
  rw [mul_comm]
  exact (le_div_iff₀ hz).mp hv

lemma scaled_speed (ht : 0 ≤ t) : lengthAt f t * ‖pair (deriv f t)‖ ≤ 3 := by
  have hl : lengthAt f t < 2 := g.tail.short t ht
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 3)
  rw [mul_pow,sq (lengthAt _ _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (g.kinetic ht) hr).trans (by linarith only [hl])

lemma small_spin (ht : 0 ≤ t) :
    ‖BoundedPair.turn f t‖ ≤ 4/(pace p * clearance mass 2 f t ^ 2) := by
  obtain ⟨J,hJ,hb⟩ := g.tail.spin_limit g.run.flight
  have h := hb t ht
  rw [tendsto_nhds_unique hJ g.limit,zero_sub,norm_neg,angularCost] at h
  apply h.trans
  norm_num [mass]
  exact le_of_eq (by ring)

lemma small_initial : |k| ≤ 1/50000 := by
  have hu := g.small_spin (le_refl 0)
  have hv : signed f 0 = k := by
    rw [signed,BoundedPair.turn,g.run.position,g.run.velocity.deriv,initial_turn]
  rw [g.spin_norm le_rfl,hv,clearance,initial_radius g.run] at hu
  apply hu.trans
  rw [div_le_div_iff₀ (by have h := g.tail.pace;norm_num; positivity) (by norm_num)]
  linarith only [pace_min g.fast]

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
