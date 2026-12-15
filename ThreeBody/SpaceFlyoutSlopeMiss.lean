module

public import ThreeBody.SpaceFlyoutSlopeBudget

/-! # A complete forward solution with strictly positive, arbitrarily small pericenters -/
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

/-- The negative projection at time t controls the full angular
momentum at every later time. -/
theorem sector (ht : 0 ≤ t) :
    signed f t < 0 ∧ ∀ s ≥ t, 999/1000*‖BoundedPair.turn f s‖ ≤ -2*signed f t := by
  obtain ⟨c,hc⟩ := g.bounded
  exact cone_strict g.zero ⟨c,fun _ hs => hc _ (ht.trans hs)⟩
    (fun _ h hh => g.allowance ht h hh) (g.excitation ht)

theorem negative (ht : 0 ≤ t) : signed f t < 0 := (g.sector ht).1

lemma initial_sign : ξ.re < 0 := by
  have he : spin A.points (A.launch p H ξ) 2 = ξ.re := congrArg Complex.re (A.across p H ξ)
  have ht := g.negative le_rfl
  rwa [signed,BoundedPair.turn,g.run.position,g.run.velocity.deriv,he] at ht

lemma inner_positive (ht : 0 ≤ t) : 0 < lengthAt f t := by
  refine lt_of_le_of_ne (norm_nonneg (pair (f t))) ?_
  intro hz
  have h := g.negative ht
  rw [signed,BoundedPair.turn_zero hz.symm] at h
  exact (lt_irrefl (0:ℝ)) h

theorem never (ht : 0 ≤ t) : Sundman.ordinary (f t) :=
  Ejection.outside_regular (g.tail.apart ht) (g.inner_positive ht)

theorem classical (ht : 0 ≤ t) :
    M.energyOf (f t) (deriv f t) = M.energyOf A.points (A.launch p H ξ) ∧
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (M.accel (f t)) t := by
  obtain ⟨he,hv,hw⟩ := (g.physical ht).regular (g.never ht)
  exact ⟨he,hv.hasDerivAt,hw⟩

/-- The two exceptional directions, parallel and perpendicular, are
both excluded by explicit strict inequalities. -/
theorem comparison :
    ∃ (l θ : ℝ) (W d : E) (phase : ℝ → ℝ) (T C : ℝ), 0 < l ∧ 0 < ‖W‖ ∧ ‖d‖ = 1 ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      innerMass M*l^2 = outerMass M*‖W‖^2 - 2*M.energyOf A.points (A.launch p H ξ) ∧
      (2/5*p < ⟪d,W⟫ ∧ 3/5*p < moment d W 2) ∧
      Tracks 2 (lenz M f) (fun _ => -d) ∧
      Tracks 2 (fun t => pair (f t)) (fun t => lengthAt f t • d) ∧
      RadialPhase.Close (fun t => pair (f t)) (fun t => RadialPhase.radial (gm M) l θ t • d) ∧
      RadialPhase.Schedule f (gm M/l^2) (l^3/gm M) θ phase T C := by
  obtain ⟨l,θ,W,d,phase,T,C,hl,hw,hd,ho,he,hi,hx,hz,hp⟩ :=
    RadialPhase.spatial (Ejection.journey g.run) g.outcome g.no_floor
  exact ⟨l,θ,W,d,phase,T,C,hl,hw,hd,ho,he,g.limits ho (hi.limit (by decide)),hi,hx,hz,hp⟩

lemma repeated :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, ∃ t > s, RadialPhase.Low (lengthAt f) t ∧
      0 < lengthAt f t ∧ lengthAt f t*t^4 ≤ C := by
  obtain ⟨_,_,_,_,_,T,C,_,_,_,_,_,_,_,_,_,hp⟩ := g.comparison
  refine ⟨C,hp.constant,fun s => ?_⟩
  obtain ⟨t,ht,hm⟩ := hp.later (b:=max T s)
  have hu := (le_max_left _ _).trans ht.le
  have hh := hp.lower t hu hm
  exact ⟨t,(le_max_right _ _).trans_lt ht,hh.1,g.inner_positive (hp.start.le.trans hu),hh.2.1⟩

end Shot

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
