module

public import ThreeBody.SpaceFlyoutSlopeMagnitude

/-! # Sharp angular momentum condition for spatial approaches -/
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

/-- One component of the total angular momentum detects a departure
from the initial plane. In particular zero spin rules this out. -/
lemma projection (M : Masses) (P Z : Triple3) :
    ⟪total M P Z,pair P⟫ = outerMass M * volume M P Z := by
  rw [total,inner_add_left,real_inner_smul_left,real_inner_smul_left,spin,
    (moment_perp _ _).1,mul_zero,zero_add]
  unfold volume
  congr 1
  simp [moment,dot3]
  ring

lemma positive_of_volume (M : Masses) (hv : 0 < volume M P Z) :
    0 < ‖total M P Z‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hh := projection M P Z
  rw [he,inner_zero_left] at hh
  exact (mul_pos (outer_pos M) hv).ne hh

/-- Every positive magnitude can be prescribed together with the
energy. The time domain extends in both directions with the usual
binary continuation, and the whole forward motion is ordinary. -/
theorem prescribed (M : Masses) (e h : ℝ) (hj : 0 < j) :
    ∃ Q V f, Approach M e h Q V univ f ∧
      0 < volume M Q V ∧ ‖total M Q V‖ = j ∧
      (∀ t ≥ 0, ‖total M (f t) (deriv f t)‖ = j) := by
  obtain ⟨A,he,hd,hr,hh⟩ := Layout.prepare_norm M e h hj
  obtain ⟨p,ξ,D,f,g,hE,hJ,hv⟩ := A.controlled he hj hr hh
  have hc := g.approach hE hd
  have hy := hc.both (norm_pos_iff.mp (positive_of_volume M hv))
  subst D
  exact ⟨_,_,f,hc,hv,hJ,fun _ ht => by rw [hc.fixed_total ht,hJ]⟩

theorem spatial_iff (M : Masses) (e h j : ℝ) :
    (∃ Q V D f, Approach M e h Q V D f ∧
      0 < volume M Q V ∧ ‖total M Q V‖ = j) ↔ 0 < j := by
  constructor
  · rintro ⟨Q,V,_,_,_,hv,rfl⟩
    exact positive_of_volume M hv
  intro hj
  obtain ⟨Q,V,f,g,hv,hJ,_⟩ := prescribed M e h hj
  exact ⟨Q,V,_,f,g,hv,hJ⟩

/-- The alternative sign is available in the initial plane, so the
zero-spin case is included for every centered energy. -/
theorem magnitude_iff (M : Masses) (e h j : ℝ) :
    (∃ Q V D f, Approach M e h Q V D f ∧ ‖total M Q V‖ = j) ↔ 0 ≤ j := by
  constructor
  · rintro ⟨_,_,_,_,_,rfl⟩
    exact norm_nonneg _
  intro hj
  obtain ⟨Q,V,D,f,g,_,he,_⟩ := planar_approach M e j h
  exact ⟨Q,V,D,f,g,by rw [he,norm_smul_of_nonneg hj,pole_norm,mul_one]⟩

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
