module

public import ThreeBody.SpatialAverageDeparture

/-! # Sharp close passes at fixed energy and angular momentum -/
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

/-- Every nonnegative magnitude occurs and either planar orientation
can be specified. A zero value leaves every future pass collision-free. -/
theorem plane (M : Masses) (e j h : ℝ) :
    ∃ Q V D f, Exact M e h Q V D f ∧
      0 < moment (pair Q) (Flyout.offset M Q) 2 ∧
      total M Q V = j • pole ∧
      (∀ t ≥ 0, planar (f t) ∧ planar (deriv f t) ∧
        total M (f t) (deriv f t) = j • pole) := by
  obtain ⟨Q,V,D,f,g,hq,hj,ht⟩ := Shooting.Inclined.planar_approach M e j h
  exact ⟨Q,V,D,f,exact_of_approach g,hq,hj,ht⟩

theorem spinless (M : Masses) (e h : ℝ) :
    ∃ Q V D f, Exact M e h Q V D f ∧
      0 < moment (pair Q) (Flyout.offset M Q) 2 ∧
      (∀ u w, M.angular Q V u w = 0) ∧
      (∀ t ≥ 0, ∀ u w, M.angular (f t) (deriv f t) u w = 0) := by
  obtain ⟨Q,V,D,f,g,hq,hj,ht⟩ := Shooting.Inclined.without_spin M e h
  exact ⟨Q,V,D,f,exact_of_approach g,hq,hj,ht⟩

/-- A genuinely spatial orbit at prescribed energy, angular momentum
magnitude and exterior clearance. The domain is all real times.
The exclusion of contact is on the nonnegative time axis. -/
theorem levels (M : Masses) (e h : ℝ) (hj : 0 < j) :
    ∃ Q V f, Exact M e h Q V univ f ∧ 0 < volume M Q V ∧
      ‖total M Q V‖ = j ∧ (∀ t ≥ 0, total M (f t) (deriv f t) = total M Q V) ∧
      (∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, 0 < ⟪moment (pair Q) (Flyout.offset M Q),jacobi M f t⟫) ∧
      (∀ T ≥ 0, IsGLB (clearances f T) 0 ∧ 0 ∉ clearances f T) := by
  obtain ⟨Q,V,f,g,hv,hJ,_⟩ := Shooting.Inclined.prescribed M e h hj
  have hc := exact_of_approach g
  exact ⟨Q,V,f,hc,hv,hJ,fun _ ht => g.fixed_total ht,exits hc hv,fun _ ht => infimum hc ht⟩

theorem spatial_level_iff (M : Masses) (e h j : ℝ) :
    (∃ Q V f, Exact M e h Q V univ f ∧ 0 < volume M Q V ∧ ‖total M Q V‖ = j) ↔ 0 < j := by
  constructor
  · rintro ⟨Q,V,_,_,hv,rfl⟩
    exact Shooting.Inclined.positive_of_volume M hv
  intro hj
  obtain ⟨Q,V,f,g,hv,hJ,_⟩ := levels M e h hj
  exact ⟨Q,V,f,g,hv,hJ⟩

end Tidal.Average

end ThreeBody.Space
