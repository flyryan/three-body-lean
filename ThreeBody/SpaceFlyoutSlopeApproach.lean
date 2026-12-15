module

public import ThreeBody.SpaceFlyoutSlopeSpace

/-! # Collision-free approach in ordinary time, arbitrary positive masses and any energy -/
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

/-- The physical conclusion in the original coordinates. The near
passes are genuine strict minima. The pair never collides on the
forward ray. No assertion of regularity in the past is needed. -/
structure Approach (M : Masses) (e h : ℝ) (Q V : Triple3) (D : Set ℝ)
    (f : ℝ → Triple3) : Prop where
  motion : MaximalFlight M Q V D f
  energy : M.energyOf Q V = e
  future : Ici 0 ⊆ D
  ordinary : ∀ t ≥ 0, Sundman.ordinary (f t)
  equations : ∀ t ≥ 0, M.energyOf (f t) (deriv f t) = e ∧
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (M.accel (f t)) t
  recedes : ∃ v > 0, ∀ t ≥ 0, h+v*t ≤ separation (f t)
  bounded : ∀ t ≥ 0, 0 < lengthAt f t ∧ lengthAt f t < 2*‖pair Q‖
  negative : ∀ t ≥ 0, moment (pair (f t)) (pair (deriv f t)) 2 < 0
  zero : Tendsto (fun t => moment (pair (f t)) (pair (deriv f t))) atTop (𝓝 0)
  minima : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, ∃ t > s,
    (∀ᶠ u in 𝓝[≠] t, lengthAt f t < lengthAt f u) ∧
    0 < lengthAt f t ∧ lengthAt f t*t^4 ≤ C
  asymptote : ∃ (l θ : ℝ) (W d : E), 0 < l ∧ 0 < ‖W‖ ∧ ‖d‖ = 1 ∧
    0 < ⟪W,d⟫ ∧ 0 < moment d W 2 ∧
    Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
    RadialPhase.Close (fun t => pair (f t)) (fun t => RadialPhase.radial (gm M) l θ t • d)

theorem Shot.approach {A : Layout M} (g : Shot A p H ξ D f)
    (he : M.energyOf A.points (A.launch p H ξ) = e) (hh : h ≤ A.d) :
    Approach M e h A.points (A.launch p H ξ) D f := by
  refine ⟨g.run,he,g.tail.future,fun _ ht => g.never ht,?_,?_,?_,fun _ ht => g.negative ht,
    g.zero,g.repeated,?_⟩
  · intro t ht
    rw [←he]
    exact g.classical ht
  · refine ⟨A.pace p,g.tail.pace,fun t ht => le_trans ?_ (g.tail.clear ht)⟩
    have hu := g.tail.grows t ht
    rw [rho,g.run.position,A.outer_radius,Layout.R,sub_zero] at hu
    rw [clearance]
    linarith only [hu,hh]
  · intro t ht
    rw [show ‖pair A.points‖ = A.a from A.inner_radius]
    exact ⟨g.inner_positive ht,g.tail.short _ ht⟩
  obtain ⟨l,θ,W,d,_,_,_,hl,hw,hd,ho,_,⟨hx,hy⟩,_,_,hz,_⟩ := g.comparison
  have hp := A.hb.trans_le g.fast
  exact ⟨l,θ,W,d,hl,hw,hd,by rw [real_inner_comm];exact lt_trans (by positivity) hx,
    lt_trans (by positivity) hy,ho,hz⟩

/-- No member of a given mass triple or sign of the centered energy
is excluded. The scalar triple product is already positive at launch. -/
theorem spatial_approach (M : Masses) (e h : ℝ) :
    ∃ Q V D f, Approach M e h Q V D f ∧
      0 < ⟪moment (pair Q) (Flyout.offset M Q),Flyout.offset M V⟫ := by
  obtain ⟨A,p,H,ξ,D,f,g,hd,he,hv⟩ := spatial M e h
  exact ⟨_,_,_,_,g.approach he hd,hv⟩

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
