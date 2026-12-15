module

public import ThreeBody.SpaceFlyoutSlopeVariation

/-! # A uniform torque bound through arbitrarily close passages -/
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

lemma allowance (ht : 0 ≤ t) (hc : 0 ≤ c)
    (he : ∀ s ≥ t, ‖BoundedPair.turn f s‖ ≤ c) :
    ∃ P₀ : ℝ → ℝ, P₀ t ≤ c/1000 ∧ (∀ u ≥ t, 0 ≤ P₀ u) ∧
      ∀ u ≥ t, ∃ (w : E) (b : ℝ),
        HasDerivAt (BoundedPair.turn f) w u ∧ HasDerivAt P₀ b u ∧ ‖w‖ ≤ 2*w 2 - b := by
  let C := 240*(M.G*M.m₁*A.a/A.u)
  have hv := g.tail.pace
  have hC : 0 < C := by
    have h₁ := M.h₁
    have hg := M.grav
    have ha := A.ha
    have hu := A.hu
    unfold C
    positivity
  let D₀ := clearance M (2*A.a) f
  let P₀ := fun u => (C / (2*A.pace p * D₀ u ^ 2))*c
  refine ⟨P₀,(mul_le_mul_of_nonneg_right (g.tax ht) hc).trans (by apply le_of_eq;ring),?_,?_⟩
  · intro u hu
    have hd : 0 < D₀ u := g.tail.positive (ht.trans hu)
    unfold P₀; positivity
  intro u hu
  have hx := ht.trans hu
  have hd : 0 < D₀ u := g.tail.positive hx
  have hs : A.pace p ≤ radialSpeed M f u := (g.tail.speed u hx).le
  have hr : HasDerivAt D₀ (radialSpeed M f u) u := g.tail.clear_rate g.run.flight hx
  have hd' : HasDerivAt (fun s => C / (2*A.pace p * D₀ s^2))
      (-(C*radialSpeed M f u/(A.pace p * D₀ u^3))) u := by
    convert! (hasDerivAt_const u C).div ((hr.pow 2).const_mul (2*A.pace p))
      (by dsimp;positivity) using 1
    simp only [zero_mul,zero_sub,Pi.pow_apply]
    norm_num
    field_simp
  refine ⟨_,_,g.drive_rate hx,hd'.mul_const c,?_⟩
  have hi : C / D₀ u ^ 3 ≤ C*radialSpeed M f u/(A.pace p * D₀ u^3) := by
    field_simp
    exact hs
  have hm := mul_le_mul hi (he u hu) (norm_nonneg _) ((by positivity : 0 ≤ C / D₀ u ^ 3).trans hi)
  rw [neg_mul,sub_neg_eq_add]
  exact (g.adverse hx).trans (add_le_add_right hm _)

lemma bounded :
    ∃ c, ∀ s ≥ 0, ‖BoundedPair.turn f s‖ ≤ c := by
  obtain ⟨J,hJ,hb⟩ := g.tail.spin_limit g.run.flight
  refine ⟨angularCost M (2*A.a) (A.pace p) / A.d^2,fun s hs => ?_⟩
  have hh := hb _ hs
  rw [tendsto_nhds_unique hJ g.zero,zero_sub,norm_neg] at hh
  exact hh.trans (div_le_div_of_nonneg_left (BoundedPair.angularCost_pos M g.tail.pos g.tail.pace).le
    (sq_pos_of_pos A.hd) (pow_le_pow_left₀ A.hd.le (g.room hs) _))

lemma excitation (ht : 0 ≤ t) : ∃ s ≥ t, BoundedPair.turn f s ≠ 0 := by
  by_contra! hh
  have he : ∀ᶠ u in 𝓝[>] t, Sundman.ordinary (f u) :=
    (g.physical ht).isolated.filter_mono (nhdsGT_le_nhdsNE t)
  obtain ⟨u,hu,ho⟩ := ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin).and he).exists
  have hr : 0 < lengthAt f u := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hp := (g.cone (ht.trans hu.le) hr
    (by rw [hh u hu.le,norm_zero,mul_zero]; exact hr.le)).1
  have hv : BoundedPair.turn f =ᶠ[𝓝 u] (fun _ => 0) :=
    (eventually_gt_nhds hu).mono fun x hx => hh x hx.le
  have hd := (g.drive_rate (ht.trans hu.le)).unique ((hasDerivAt_const u (0:E)).congr_of_eventuallyEq hv)
  rw [hd] at hp
  exact (lt_irrefl (0:ℝ)) hp

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
