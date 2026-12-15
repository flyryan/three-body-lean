module

public import ThreeBody.SpaceFlyoutPreciseSwitch

/-! # The entire closest-approach diagram on the launch interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
open _root_.ThreeBody.Space.Tidal.Shooting.Steps

/-- Launch settings with two different times attaining the global minimum. -/
def twoDates (p : ℝ) := { k ∈ zone | ∃ D f,
    MaximalFlight mass initial (Tilt.velocity p k) D f ∧ ∃ t u, t < u ∧ Hit f t ∧ Hit f u }

/-- A finite readout of the physical minimum for every input in the rectangle. -/
structure Diagram (k : ℝ) (f : ℝ → Triple3) (τ : ℕ → ℝ) : Prop where
  dates : ∀ n : ℕ, τ n ∈ Icc (1570796296/10^9*((n:ℝ)+1/2)) (1570796358/10^9*((n:ℝ)+1/2))
  ordered : StrictMono τ
  passes : ∀ t > 0, IsLocalMin (lengthAt f) t ↔ ∃ n, t = τ n
  attained : ∃ t, Hit f t
  error : ∀ n ∈ contenders, |2*√(lengthAt f (τ n))-score k n| ≤ margin
  forecast : ∀ n, Best k n → |2*√(minimum f) - score k n| ≤ margin
  list : ∀ t, Hit f t → ∃ n ∈ contenders, t = τ n ∧
    ∀ i ∈ contenders, score k n ≤ score k i + 2*margin
  certain : ∀ n, Clear k n → ∀ t, Hit f t ↔ t = τ n

namespace Signal
variable (H : Signal p)
include H

theorem ties :
    twoDates p = zone ∩ Set.range (cut (Curve.constant H.one)) := by
  ext k
  let g := Curve.constant H.one
  constructor
  · rintro ⟨hk,D,f,hl,ht⟩
    obtain ⟨τ,hτ⟩ := applies g (zone_allowed hk) hl
    exact ⟨hk,hτ.twice.mp ht⟩
  rintro ⟨hk,h⟩
  obtain ⟨D,f,τ,hτ⟩ := realize g (zone_allowed hk)
  exact ⟨hk,D,f,hτ.launch,hτ.twice.mpr h⟩

theorem diagram (hk : k ∈ zone) : Diagram k F.f F.date := by
  have hh := report (Curve.constant H.one) F
  exact ⟨precise_calendar F (zone_small hk),hh.ordered,hh.passes,
    hh.attained.mpr (H.fine hk).right,fun _ hn => H.approximate F hk (district_of hn),
    fun _ => H.read_score F hk,fun _ => H.shortlist F hk,fun _ => H.clear F hk⟩

theorem all (hk : k ∈ zone) :
    (∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧ Diagram k f τ) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f → ∃ τ, Diagram k f τ := by
  have ha := zone_allowed hk
  let g := Curve.constant H.one
  obtain ⟨S⟩ := g.pull ha
  refine ⟨⟨_,_,_,S.trial.run,H.diagram S hk⟩,?_⟩
  intro D f hl
  obtain ⟨T,rfl,rfl⟩ := from_launch g ha hl
  exact ⟨_,H.diagram T hk⟩

end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
