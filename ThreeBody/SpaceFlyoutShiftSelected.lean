module

public import ThreeBody.SpaceFlyoutShiftRelative

/-! # Realizing rounded choices as physical initial conditions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Depth Depth.Pass
variable {φ : ℝ → ℝ} {δ : ℝ}

structure Selected (p k r : ℝ) (lower : Prop) : Prop where
  valid : 1 ≤ p ∧ |k| ≤ 1/100
  exists_motion : ∃ D f, MaximalFlight mass initial (Tilt.velocity p k) D f
  flight : ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f →
    (∀ t ≥ 0, t ∈ D ∧ 500+49/50*p*t ≤ ‖jacobi mass f t‖ ∧ 498 ≤ Ejection.separation (f t)
      ∧ lengthAt f t ≤ 11/10) ∧
    (Average.minima f).NeBot ∧
    Tendsto (lengthAt f) (Average.minima f) (𝓝 (liminf (lengthAt f) atTop)) ∧
    |liminf (lengthAt f) atTop - r| ≤ 11/1000*r ∧
    (lower → ∀ t ≥ 0, Sundman.ordinary (f t) ∧ HasDerivAt f (deriv f t) t ∧
      HasDerivAt (deriv f) (mass.accel (f t)) t ∧ 949/1000*r < lengthAt f t)

/-- Choose either inverse and perturb its velocity by at most 1% of the
square root of the requested distance. The sign of the exact choice
determines which additional guarantee is made about earlier events. -/
theorem selected (g : Curve φ) (F : Sweep (φ a) a) (hr : 0 < r)
    (hm : r ≤ (Shift.maximum:ℝ)) (he : final.distance F = r) (hδ : 10000*(a-k)^2 ≤ r) :
    Selected (φ k) k r (a < g.tuned) := by
  have hk := permitted F (he.trans_le hm) (hδ.trans_eq he.symm)
  obtain ⟨G⟩ := g.pull hk
  refine ⟨⟨g.fast k,hk⟩,⟨G.D,G.f,(g.catalog G).launch⟩,?_⟩
  intro D f H
  have T : Trial (φ k) k D f := ⟨H,g.fast _,hk⟩
  obtain ⟨α,R⟩ := T.exists_ray
  let S : Sweep (φ k) k := ⟨D,f,α,T,R⟩
  obtain ⟨h₁,h₂,_⟩ := S.minima_law
  have h₃ := rounding_relative final g F S he hδ
  refine ⟨?_,h₁,h₂,h₃,?_⟩
  · intro t ht
    obtain ⟨hd,hs,hl,hj⟩ := S.duration ht
    exact ⟨hd,hj,hs,hl⟩
  intro hl t ht
  have hs : k < g.tuned := by
    rw [←final_center g] at hl ⊢
    exact preserve_side final g F S hl he hδ
  have hb : 949/1000*r < lengthAt S.f t := by
    linarith only [hr, (abs_le.mp h₃).1, left_floor g S hs.le ht]
  have ho := (S.regular ht).mpr ((by positivity : 0 < 949/1000*r).trans hb)
  obtain ⟨hx,hv⟩ := (g.catalog S).newton t ht ho
  exact ⟨ho,hx,hv,hb⟩

end Tidal.Shooting.Shift

end ThreeBody.Space
