module

public import ThreeBody.SpaceFlyoutSlopeEnergyControl

/-! # Eccentricity control from launch to infinity, including any intermediate contacts -/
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

lemma vector_perp (M : Masses) (P Z : Triple3) :
    ⟪spin P Z, vector (gm M) (pair P) (pair Z)⟫ = 0 := by
  obtain ⟨hx,hy⟩ := moment_perp (pair P) (pair Z)
  rw [spin,vector,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hx,hy]
  ring

namespace Shot

variable {A : Layout M} (g : Shot A p H ξ D f)
include g

omit g in
lemma perp : ⟪BoundedPair.turn f t,lenz M f t⟫ = 0 := by
  by_cases hh : pair (f t) = 0
  · rw [BoundedPair.turn_zero (norm_eq_zero.mpr hh),inner_zero_left]
  rw [lenz,ite_eq_right hh,BoundedPair.turn]
  exact vector_perp _ _ _

lemma initial_lenz : lenz M f 0 = (‖A.transverse ξ‖^2/A.u^2-1) • base := by
  rw [RadialPhase.lenz_regular M g.start,vector,g.run.position,g.run.velocity.deriv,A.x0,A.u0,
    norm_smul_of_nonneg A.ha.le,base_norm,mul_one,real_inner_smul_left]
  have hx : ⟪base,A.transverse ξ⟫ = 0 := by
    rw [Layout.transverse,real_inner_smul_right,cross_normal,mul_zero]
  rw [hx,mul_zero,zero_div,zero_smul,sub_zero,smul_smul,←A.inner]
  have ha := A.ha
  have hu := A.hu
  congr 1
  field_simp

lemma initial_close : ‖lenz M f 0 + base‖ ≤ 1/10000 := by
  rw [g.initial_lenz,show (‖A.transverse ξ‖^2/A.u^2-1) • base + base =
      (‖A.transverse ξ‖^2/A.u^2) • base by module,
    norm_smul_of_nonneg (by positivity),base_norm,mul_one,
    div_le_iff₀ (sq_pos_of_pos A.hu)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (A.small_velocity g.small) 2]

lemma rates (ht : 0 ≤ t) : HasDerivAt (lenz M f) (response M f t) t := by
  rcases ht.eq_or_lt with rfl|hu
  · exact RadialPhase.lenz_rate (g.physical le_rfl) g.start
  exact g.leg.vector_deriv hu

lemma drift : ∃ x : E, Tendsto (lenz M f) atTop (𝓝 x) ∧
    ∀ t ≥ 0, ‖x - lenz M f t‖ ≤ 1/10000 := by
  have hh := M.grav
  have hm := M.h₁
  have ha := A.ha
  have hu := A.hu
  obtain ⟨x,hx,hb⟩ := BoundedPair.power_tail (m := lenz M f) (T:=0) (n:=2)
    (by decide) (by positivity : 0 < 32*(M.G*M.m₁*A.a/A.u)) g.tail.pace
    (fun _ ht => g.tail.positive ht) g.tail.widen (fun _ ht => (g.tail.speed _ ht).le)
    (fun _ ht => g.tail.clear_rate g.run.flight ht) (fun _ ht => ⟨_,g.rates ht,g.response_bound ht⟩)
  refine ⟨x,hx,fun t ht => (hb _ ht).trans ?_⟩
  have hp := g.tail.pace
  have hd := g.tail.positive ht
  norm_num
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have ht' := mul_le_mul (A.cover g.fast)
    (pow_le_pow_left₀ A.hd.le (g.room ht) 2) (by positivity) hp.le
  have hw := A.weak
  rw [div_le_div_iff₀ (mul_pos A.hb (sq_pos_of_pos A.hd)) (by norm_num)] at hw
  linarith only [ht',hw,mul_pos A.hb (sq_pos_of_pos A.hd)]

lemma steady (ht : 0 ≤ t) : ‖lenz M f t + base‖ ≤ 1/1000 := by
  obtain ⟨x,_,hy⟩ := g.drift
  have hx := hy _ ht
  rw [norm_sub_rev] at hx
  rw [show lenz M f t + base =
    lenz M f t - x + (x - lenz M f 0) + (lenz M f 0 + base) by abel]
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add hx (hy _ le_rfl))) g.initial_close).trans
    (by norm_num)

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
