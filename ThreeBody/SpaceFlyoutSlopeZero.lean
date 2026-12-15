module

public import ThreeBody.SpaceFlyoutSlopeLenz

/-! # The two constraints force the full limiting spin to vanish -/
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

/-- The unprescribed component is eliminated by orthogonality to
the eccentricity vector. At a binary the spin is zero by definition. -/
theorem zero : Tendsto (BoundedPair.turn f) atTop (𝓝 0) := by
  obtain ⟨J,hJ,he⟩ := g.targeted
  obtain ⟨x,hx,_⟩ := g.drift
  have hf : ⟪J,x⟫ = 0 := by
    have h : Tendsto (fun t => ⟪BoundedPair.turn f t,lenz M f t⟫) atTop (𝓝 ⟪J,x⟫) :=
      hJ.inner hx
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall fun _ => perp.symm))
  have hb := le_of_tendsto ((hx.add_const base).norm)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => g.steady ht)
  have ht := (abs_le.mp ((component _ 0).trans hb)).2
  simp [base] at ht
  have hn : x 0 ≠ 0 := by linarith only [ht]
  have h₂ : J 2 = 0 := congrArg Complex.re he
  have h₁ : J 1 = 0 := neg_eq_zero.mp (show -(J 1) = 0 from congrArg Complex.im he)
  rw [dot3,h₁,h₂,zero_mul,zero_mul,add_zero,add_zero] at hf
  have h₀ := (mul_eq_zero.mp hf).resolve_right hn
  have hu : J = 0 := by ext i; fin_cases i <;> simp [h₀,h₁,h₂]
  rwa [hu] at hJ

lemma visits : BoundedPair.SmallVisits f := g.tail.quartic g.run.flight g.zero

lemma no_floor : ¬ Detection.Hyperbolic M D f :=
  (g.outcome.singular_iff (Ejection.journey g.run)).mpr ⟨g.zero,g.visits⟩

lemma towards (ht : 0 ≤ t) :
    ‖pair (f t) - lengthAt f t • base‖ ≤
      (2/A.u) * ‖BoundedPair.turn f t‖ + lengthAt f t / 1000 := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  rw [show pair (f t) - lengthAt f t • base =
    (pair (f t) + lengthAt f t • lenz M f t) -
      lengthAt f t • (lenz M f t + base) by rw [smul_add]; abel]
  apply (norm_sub_le _ _).trans
  rw [g.leg.vector_dist (t:=t) ht,norm_smul_of_nonneg hr]
  apply add_le_add
  · apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (g.scaled_speed ht) (norm_nonneg _)) (gm_pos M).le).trans
    apply le_of_eq
    rw [←A.inner]
    have ha := A.ha
    have hu := A.hu
    field_simp
  exact (mul_le_mul_of_nonneg_left (g.steady ht) hr).trans (by apply le_of_eq;ring)

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
