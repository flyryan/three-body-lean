module

public import ThreeBody.SpaceFlyoutPreciseMidpoint

/-! # The unique closest approach and its physical date -/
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

structure CorePass (D : Set ℝ) (f : ℝ → Triple3) (τ : ℕ → ℝ) : Prop where
  ordered : StrictMono τ
  positive : ∀ n, 0 < τ n
  complete : ∀ t ≥ 0, t ∈ D ∧ Sundman.ordinary (f t)
  passes : ∀ t > 0, IsLocalMin (lengthAt f) t ↔ ∃ n, t = τ n
  only : ∀ t, Hit f t ↔ t = τ 19639
  time : τ 19639 ∈ Ioo (308496538/10000) (308496551/10000)
  size : minimum f ∈ Ioo (57/10^30) (74/10^30)
  next : 2/10^28 < lengthAt f (τ 19640)

namespace Signal
variable (H : Signal p)
include H

theorem point (hk : k ∈ core) : CorePass F.D F.f F.date := by
  have h := H.mid_across hk
  have q := report (Curve.constant H.one) F
  have he : ∀ t, Hit F.f t → t = F.date 19639 := by
    intro t ht
    rcases h.closest F ht with hh|hh
    · exact hh
    have h₁ := (H.mid_size F hk).2
    have h₂ := H.next_size F hk
    have h₃ := le_time F.f (le_trans (by positivity) (q.dates 19639).1)
    have h₄ : lengthAt F.f (F.date 19640) = minimum F.f := hh ▸ ht.2
    linarith only [h₁,h₂,h₃,h₄]
  obtain ⟨a,ha⟩ := q.attained.mpr h.right
  have hit : Hit F.f (F.date 19639) := (he a ha) ▸ ha
  have hm : minimum F.f ∈ Ioo (57/10^30) (74/10^30) := hit.2 ▸ H.mid_size F hk
  refine ⟨q.ordered,?_,?_,q.passes,fun t => ⟨he t,fun h' => h'.symm ▸ hit⟩,
    ?_,hm,H.next_size F hk⟩
  · intro i
    exact lt_of_lt_of_le (by positivity) (q.dates i).1
  · intro t ht
    refine ⟨(q.motion _ ht).1,?_⟩
    by_contra hx
    obtain ⟨i,hi,hi'⟩ := (q.contact t ht).mp hx
    have hz := (pass_zero q ht).mpr ⟨i,hi,hi'⟩
    linarith only [hm.1,le_time F.f ht,hz]
  have hc := precise_calendar F (zone_small (included hk)) 19639
  norm_num at hc
  constructor <;> linarith only [hc.1,hc.2]

theorem physical (hk : k ∈ core) :
    (∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧ CorePass D f τ) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f → ∃ τ, CorePass D f τ := by
  have ha := zone_allowed (included hk)
  let g := Curve.constant H.one
  obtain ⟨S⟩ := g.pull ha
  refine ⟨⟨_,_,_,S.trial.run,H.point S hk⟩,?_⟩
  intro D f hl
  obtain ⟨T,rfl,rfl⟩ := from_launch g ha hl
  exact ⟨_,H.point T hk⟩

end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
