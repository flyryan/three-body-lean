module

public import ThreeBody.SpaceFlyoutSlopeZero

/-! # Direction of the escaping body in the spatial family -/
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
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

namespace Shot

variable {A : Layout M} (g : Shot A p H ξ D f)
include g

lemma terminal_velocity :
    ∃ W : E, Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      ∀ t ≥ 0, ‖W - deriv (jacobi M f) t‖ ≤ A.b/500 := by
  obtain ⟨W,hW,_,hw⟩ := g.tail.velocity_limit g.run.flight
  refine ⟨W,hW,fun t ht => (hw _ ht).trans ?_⟩
  have hm := mul_le_mul (A.cover g.fast) (g.room ht) A.hd.le g.tail.pace.le
  have hn := mul_le_mul_of_nonneg_left hm A.hb.le
  have he := A.fast
  rw [div_le_div_iff₀ A.hd (by norm_num)] at he
  rw [div_le_div_iff₀ (mul_pos g.tail.pace (g.tail.positive ht)) (by norm_num)]
  linarith only [hn,he]

lemma course (ht : 0 ≤ t) : ‖deriv (jacobi M f) t - p • axis‖ ≤ p/32 := by
  obtain ⟨W,_,hw⟩ := g.terminal_velocity
  have hu := hw t ht
  rw [norm_sub_rev] at hu
  have hh := hw 0 le_rfl
  rw [A.initial_rate g.run] at hh
  have hh' : ‖W - p • axis‖ ≤ A.b/500 + A.b/100 := by
    rw [show W - p • axis = W - (p • axis + H) + H by abel]
    exact (norm_add_le _ _).trans (add_le_add hh g.bias.2)
  apply (norm_sub_le_norm_sub_add_norm_sub _ W _).trans
  linarith only [hu,hh',g.fast,A.hb]

lemma direction (ht : 0 ≤ t) :
    ‖jacobi M f t - (A.R+p*t) • axis‖ ≤ (A.R+p*t)/32 := by
  let z := fun u : ℝ => jacobi M f u - (A.R+p*u) • axis
  have hh (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt z (deriv (jacobi M f) u - p • axis) u := by
    have hd : HasDerivAt (fun s => A.R+p*s) p u := by
      simpa using (((hasDerivAt_id' u).const_mul p).const_add A.R)
    exact (Ejection.spectator_diff (g.physical hu) (g.tail.apart hu)).hasDerivAt.sub
      (hd.smul_const axis)
  have hz : z 0 = 0 := by simp [z,jacobi,g.run.position,A.y0]
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun u => deriv (jacobi M f) u - p • axis) (a:=0) (b:=t) (C:=p/32)
    (fun u hu => (hh u hu.1).hasDerivWithinAt) (fun u hu => g.course hu.1)
    t (right_mem_Icc.mpr ht)
  rw [hz,sub_zero] at he
  exact he.trans (by linarith only [A.hR])

lemma size (ht : 0 ≤ t) : 500*A.a ≤ A.R+p*t :=
  A.radius.trans (le_add_of_nonneg_right (mul_nonneg (A.hb.le.trans g.fast) ht))

lemma norm_cap (ht : 0 ≤ t) : ‖jacobi M f t‖ ≤ 33/32*(A.R+p*t) := by
  have h := norm_le_norm_sub_add (jacobi M f t) ((A.R+p*t) • axis)
  have hp := ((mul_pos (by norm_num : (0:ℝ)<500) A.ha).le.trans (g.size ht))
  rw [norm_smul_of_nonneg hp,axis_norm] at h
  linarith only [g.direction ht,h]

lemma limits {d : E} (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W))
    (h : Tendsto (lenz M f) atTop (𝓝 (-d))) :
    2/5*p < ⟪d,W⟫ ∧ 3/5*p < moment d W 2 := by
  have hx : ‖d - (1:ℝ) • base‖ ≤ 1/8 := by
    have hh := le_of_tendsto ((h.add_const base).norm)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => g.steady ht)
    rw [one_smul,←norm_neg,neg_sub,sub_eq_neg_add]
    exact hh.trans (by norm_num)
  have hy := le_of_tendsto ((hW.sub_const (p • axis)).norm)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => g.course ht)
  simpa using oblique one_pos (A.hb.trans_le g.fast) hx hy

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
