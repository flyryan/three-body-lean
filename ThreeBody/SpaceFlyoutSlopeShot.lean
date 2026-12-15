module

public import ThreeBody.SpaceFlyoutSlopeOpening

/-! # A release with two prescribed zero components at infinity -/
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

/-- No regularity at positive physical times or limiting angular
momentum along the initial pair axis is postulated here. -/
structure Shot (A : Layout M) (p : ℝ) (H : E) (ξ : ℂ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  run : MaximalFlight M A.points (A.launch p H ξ) D f
  fast : A.b ≤ p
  bias : A.Bias H
  small : A.zone ξ
  targeted : ∃ J, Tendsto (BoundedPair.turn f) atTop (𝓝 J) ∧ Bundle.dial J = 0

namespace Layout
variable (A : Layout M)

/-- The initial velocity can depend continuously on both shooting
parameters. The data are repeated along the full disc, not just its rim. -/
theorem shoot (hc : Continuous F) (ht : Continuous τ)
    (hp : ∀ ξ, A.zone ξ → A.b ≤ F ξ) (ho : ∀ ξ, A.zone ξ → A.Bias (τ ξ)) :
    ∃ ξ D f, Shot A (F ξ) (τ ξ) ξ D f := by
  obtain ⟨G⟩ := bundle_exists M A.ordinary (A.launch_cont hc ht)
  have hi (ξ : ℂ) (hz : ‖ξ‖ < A.margin) :
      (G.row ξ).admissible (2*A.a) (A.b/2) 0 := by
    have hy : A.zone ξ := hz.le
    exact ⟨A.pace (F ξ),A.cover (hp ξ hy),
      A.departure ((G.row ξ).maximal 0) (hp ξ hy) (ho ξ hy) hy⟩
  obtain ⟨ξ,hξ,hj⟩ := G.two (_root_.half_pos A.hb) hi
    (_root_.half_pos A.hmargin) (_root_.half_lt_self A.hmargin)
    (fun z => A.across (F z) (τ z) z) A.affordable
  exact ⟨ξ,_,_,(G.row ξ).maximal 0,hp ξ hξ.le,ho ξ hξ.le,hξ.le,
    G.limit ξ,(G.row ξ).final_value (hi ξ hξ),hj⟩

theorem tuned (he : -(A.budget/2) ≤ e)
    (ht : Continuous τ) (ho : ∀ ξ, A.zone ξ → A.Bias (τ ξ)) :
    ∃ p ξ D f, Shot A p (τ ξ) ξ D f ∧ M.energyOf A.points (A.launch p (τ ξ) ξ) = e := by
  obtain ⟨ξ,D,f,g⟩ := A.shoot (A.speed_cont e ht) ht (fun _ _ => A.speed_min _ _ _) ho
  exact ⟨_,_,_,_,g,A.prescribed he g.bias g.small⟩

end Layout

namespace Shot

variable {A : Layout M} (g : Shot A p H ξ D f)
include g

lemma tail : Tail M (M.energyOf A.points (A.launch p H ξ)) (2*A.a) D f 0 (A.pace p) :=
  A.departure g.run g.fast g.bias g.small

def leg : Leg M f := ⟨_,0,2*A.a,A.pace p,D,g.run.flight,g.tail⟩

lemma future (ht : 0 ≤ t) : t ∈ D := g.tail.future ht

lemma physical (ht : 0 ≤ t) : Physical M (M.energyOf A.points (A.launch p H ξ)) f t :=
  g.run.flight.laws _ (g.future ht)

lemma outcome : Outcome D f := g.tail.outcome

lemma start : Sundman.ordinary (f 0) := g.run.position.symm ▸ A.ordinary

lemma outer (ht : 0 ≤ t) : A.R + 9/10*p*t ≤ ‖jacobi M f t‖ := by
  have hh := g.tail.grows t ht
  rw [rho,g.run.position,A.outer_radius,sub_zero] at hh
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (A.drift g.fast) ht) _).trans hh

lemma room (ht : 0 ≤ t) : A.d ≤ clearance M (2*A.a) f t := by
  have hh := g.tail.grows t ht
  rw [rho,g.run.position,A.outer_radius,sub_zero,Layout.R] at hh
  rw [clearance]
  linarith only [hh,mul_nonneg g.tail.pace.le ht]

lemma apart (ht : 0 ≤ t) : A.d ≤ separation (f t) := (g.room ht).trans (g.tail.clear ht)

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
