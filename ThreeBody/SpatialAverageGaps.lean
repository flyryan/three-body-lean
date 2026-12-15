module

public import ThreeBody.SpatialAverageRange

/-! # Prescribing the initial gap at prescribed integrals of motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open Shooting.Inclined (Approach spatial_approach)
variable {D : Set ℝ} {Q V : Triple3} {f : ℝ → Triple3} {h : ℝ}
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (Layout Shot total)
open BoundedPair (binding binding_pos)
open Shooting.Tilt (axis axis_norm)
variable {A : Layout M} {H W d : E} {j l θ p : ℝ} {ξ : ℂ}
open Shooting.Inclined (volume pole)
open Shooting (planar)

/-- The initial pair separation can be fixed in addition to both
integrals of motion. All real signed angular momenta, including zero. -/
theorem planar_gap (M : Masses) (e j h : ℝ) (ha : 0 < a) (hs : 4 * |e| * a ≤ binding M) :
    ∃ Q V D f b, RangeLaw M e h Q V D f a b ∧
      0 < moment (pair Q) (Flyout.offset M Q) 2 ∧
      total M Q V = j • pole ∧
      (∀ t ≥ 0, planar (f t) ∧ planar (deriv f t) ∧
        total M (f t) (deriv f t) = j • pole) := by
  obtain ⟨A,rfl,hd,hr⟩ := Layout.choose M ha j h
  obtain ⟨hx,he⟩ := suitable A hs
  obtain ⟨p,k,D,f,g,hE,hJ,hV⟩ := A.planar_shot he hr
  obtain ⟨b,hb⟩ := range_law g hE hd hx
  refine ⟨_,_,_,_,b,hb,A.initial_area,hJ,?_⟩
  intro t ht
  exact ⟨Shooting.plane_preserved g.run A.plane_position hV (g.future ht),
    Shooting.velocity_planar g.run A.plane_position hV (g.future ht),
    (hb.fixed_total ht).trans hJ⟩

/-- The same scale law in three dimensions with prescribed nonzero
angular momentum magnitude. There is no restriction on h. -/
theorem spatial_gap (M : Masses) (e h : ℝ) (hj : 0 < j) (ha : 0 < a)
    (hs : 4 * |e| * a ≤ binding M) (hr : a * (innerMass M^2*gm M) ≤ j^2) :
    ∃ Q V f b, RangeLaw M e h Q V univ f a b ∧ 0 < volume M Q V ∧
      ‖total M Q V‖ = j ∧ (∀ t ≥ 0, total M (f t) (deriv f t) = total M Q V) ∧
      (∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
        0 < ⟪moment (pair Q) (Flyout.offset M Q),jacobi M f t⟫) := by
  obtain ⟨A,rfl,hd,hR⟩ := Layout.choose M ha (2*j) h
  obtain ⟨hx,he⟩ := suitable A hs
  obtain ⟨p,ξ,D,f,g,hE,hJ,hv⟩ := A.controlled he hj hR (small_spin A hj hr)
  obtain ⟨b,hb⟩ := range_law g hE hd hx
  have hd' := hb.both (norm_pos_iff.mp (Shooting.Inclined.positive_of_volume M hv))
  subst D
  exact ⟨_,_,_,_,hb,hv,hJ,fun _ ht => hb.fixed_total ht,exits hb.toExact hv⟩

end Tidal.Average

end ThreeBody.Space
