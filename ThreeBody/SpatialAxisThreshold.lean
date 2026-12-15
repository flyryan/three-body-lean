module

public import ThreeBody.SpatialAxisPericenter
public import ThreeBody.SpaceFlyoutReserveOrVisits
public import ThreeBody.Spatial

/-! # Detecting a collision and bounding the minimum in every window -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Isosceles
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

open Flyout (innerMass outerMass inner_pos outer_pos)
open Detection (innerRadius outerRadius rho positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)
open Ejection.Line (pt flip)
open BoundedPair (lengthAt curve)

namespace Example
open BoundedPair (Tail Opening clearance)

namespace Control
variable (i : Control u D f)
include i

theorem annulus : Detection.Hyperbolic system D f ↔ u ≠ 0 := by
  obtain ⟨J,hJ,hj,_⟩ := i.outcome.alternatives (Ejection.journey i.launch)
  have he : Tendsto (BoundedPair.turn f) atTop (𝓝 (pt u)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => (i.constant (i.times ht)).symm)
  rw [←hj,tendsto_nhds_unique hJ he,←norm_pos_iff,Ejection.Line.pt_norm,abs_pos]

theorem contact_iff (hs : 0 ≤ s) :
    (∃ t ∈ Ioo s (s+4), (f t).2.1 = (f t).2.2) ↔ u = 0 := by
  refine ⟨?_,fun h => i.collides h hs⟩
  rintro ⟨t,ht,he⟩
  by_contra hn
  have hh := i.length_pos hn (hs.trans ht.1.le)
  simp [lengthAt,innerRadius,pair,he] at hh

/-- Every window has a minimum with the same explicit error bounds. -/
theorem window (hs : 0 ≤ s) :
    ∃ t ∈ Icc s (s+6), IsMinOn (lengthAt f) (Icc s (s+6)) t ∧
      lower u ≤ lengthAt f t ∧ lengthAt f t ≤ upper u := by
  obtain ⟨x,hx,_,hb⟩ := i.pericenter hs
  obtain ⟨t,ht,he⟩ := isCompact_Icc.exists_isMinOn ⟨x,Ioo_subset_Icc_self hx⟩
    (i.continuous.mono (fun _ h => hs.trans h.1))
  exact ⟨t,ht,he,i.minimum (hs.trans ht.1),(he (Ioo_subset_Icc_self hx)).trans hb⟩

end Control

theorem exists_control (hu : |u| ≤ 1/2) : ∃ D f, Control u D f := by
  obtain ⟨D,f,H⟩ := spatial system points (velocities u) ordinary
  exact ⟨D,f,control H hu⟩

end Example

end Tidal.Isosceles

end ThreeBody.Space
