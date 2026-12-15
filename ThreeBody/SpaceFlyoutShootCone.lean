module

public import ThreeBody.SpaceFlyoutShootLenz

/-! # Directions of the inner pair and the receding body -/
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

lemma inner_direction (ht : 0 ≤ t) :
    ‖pair (f t) - lengthAt f t • base‖ ≤
      2 * |signed f t| + lengthAt f t / 1000 := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  have hx := g.leg.vector_dist (t:=t) ht
  rw [g.spin_norm ht,show gm mass = 2 by norm_num [gm,mass]] at hx
  rw [show pair (f t) - lengthAt f t • base =
    (pair (f t) + lengthAt f t • lenz mass f t) -
      lengthAt f t • (lenz mass f t + base) by rw [smul_add]; abel]
  apply (norm_sub_le _ _).trans
  rw [hx,norm_smul_of_nonneg hr]
  have h := mul_le_mul_of_nonneg_right (g.scaled_speed ht) (abs_nonneg (signed f t))
  have he := mul_le_mul_of_nonneg_left (g.steady ht) hr
  linarith only [h,he,abs_nonneg (signed f t)]

lemma outer_velocity :
    ∃ W : E, Tendsto (deriv (jacobi mass f)) atTop (𝓝 W) ∧
      ∀ t ≥ 0, ‖W - deriv (jacobi mass f) t‖ ≤ 1/140 := by
  obtain ⟨W,hW,_,hw⟩ := g.tail.velocity_limit g.run.flight
  refine ⟨W,hW,fun t ht => (hw _ ht).trans ?_⟩
  rw [gravity,div_le_div_iff₀ (mul_pos g.tail.pace (g.tail.positive ht)) (by norm_num)]
  linarith only [mul_le_mul (pace_min g.fast) (g.clear ht) (by norm_num) g.tail.pace.le]

lemma start_speed : deriv (jacobi mass f) 0 = p • axis :=
  (Flyout.offset_deriv mass g.run.velocity).deriv.trans (velocity_offset _ _)

lemma course (ht : 0 ≤ t) : ‖deriv (jacobi mass f) t - p • axis‖ ≤ 1/70 := by
  obtain ⟨W,_,hw⟩ := g.outer_velocity
  have hu := hw t ht
  rw [norm_sub_rev] at hu
  rw [←g.start_speed]
  exact (norm_sub_le_norm_sub_add_norm_sub _ W _).trans
    ((add_le_add hu (hw _ le_rfl)).trans (by norm_num))

lemma outer_direction (ht : 0 ≤ t) :
    ‖jacobi mass f t - (500+p*t) • axis‖ ≤ (500+p*t)/70 := by
  let z := fun u : ℝ => jacobi mass f u - (500+p*u) • axis
  have hh (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt z (deriv (jacobi mass f) u - p • axis) u := by
    have hd : HasDerivAt (fun s => 500+p*s) p u := by
      simpa using (((hasDerivAt_id' u).const_mul p).const_add 500)
    exact (Ejection.spectator_diff (g.physical hu) (g.tail.apart hu)).hasDerivAt.sub
      (hd.smul_const axis)
  have hz : z 0 = 0 := by simp [z,jacobi,g.run.position,initial_offset]
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun u => deriv (jacobi mass f) u - p • axis) (a:=0) (b:=t) (C:=1/70)
    (fun u hu => (hh u hu.1).hasDerivWithinAt) (fun u hu => g.course hu.1)
    t (right_mem_Icc.mpr ht)
  rw [hz,sub_zero] at he
  exact he.trans (by nlinarith only [mul_le_mul_of_nonneg_right g.fast ht])

lemma scale_pos (ht : 0 ≤ t) : 0 < 500+p*t := by
  have hp : 0 < p := zero_lt_one.trans_le g.fast
  positivity

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
