module

public import ThreeBody.SpaceFlyoutSlopePlane

/-! # Planar approach at every prescribed energy and angular momentum -/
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

lemma Layout.initial_area (A : Layout M) :
    0 < moment (pair A.points) (Flyout.offset M A.points) 2 := by
  rw [A.x0,A.y0]
  have ha := A.ha
  have hr := A.hR
  simp [moment,base,axis]
  positivity

theorem planar_approach (M : Masses) (e j h : ℝ) :
    ∃ Q V D f, Approach M e h Q V D f ∧
      0 < moment (pair Q) (Flyout.offset M Q) 2 ∧
      total M Q V = j • pole ∧
      (∀ t ≥ 0, planar (f t) ∧ planar (deriv f t) ∧
        total M (f t) (deriv f t) = j • pole) := by
  obtain ⟨A,he,hd,hj⟩ := Layout.prepare_all M e j h
  obtain ⟨p,k,D,f,g,hE,hJ,hV⟩ := A.planar_shot he hj
  have hc := g.approach hE hd
  exact ⟨_,_,_,_,hc,A.initial_area,hJ,fun t ht =>
    ⟨plane_preserved g.run A.plane_position hV (g.future ht),
      velocity_planar g.run A.plane_position hV (g.future ht),(hc.fixed_total ht).trans hJ⟩⟩

/-- The zero angular momentum case has a nondegenerate initial
triangle and nonzero pair spin at every finite future time. -/
theorem without_spin (M : Masses) (e h : ℝ) :
    ∃ Q V D f, Approach M e h Q V D f ∧
      0 < moment (pair Q) (Flyout.offset M Q) 2 ∧
      (∀ u w, M.angular Q V u w = 0) ∧
      (∀ t ≥ 0, ∀ u w, M.angular (f t) (deriv f t) u w = 0) := by
  obtain ⟨Q,V,D,f,g,hq,hj,_⟩ := planar_approach M e 0 h
  rw [zero_smul,total_zero] at hj
  exact ⟨Q,V,D,f,g,hq,hj,fun _ ht u w => (g.conserved ht u w).trans (hj u w)⟩

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
