module

public import ThreeBody.SpaceFlyoutPreciseAccuracy

/-! # The physical guarantees of the finite rational readout -/
@[expose] public section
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
namespace Lookup
variable {X Δ : ℚ} {τ : ℕ → ℝ}
variable {o : Output}

/-- All future global minima, in physical time. A singleton list certifies
a unique closest pass and a positive lower bound excludes any collision. -/
structure Correct (o : Output) (D : Set ℝ) (f : ℝ → Triple3) (τ : ℕ → ℝ) : Prop where
  future : ∀ t ≥ 0, t ∈ D ∧ (o.lo:ℝ) ≤ lengthAt f t ∧
    (0 < o.lo → Sundman.ordinary (f t))
  ordered : StrictMono τ
  passes : ∀ t > 0, IsLocalMin (lengthAt f) t ↔ ∃ n, t = τ n
  found : ∃ t, Hit f t
  enclosed : minimum f ∈ Icc (o.lo:ℝ) (o.hi:ℝ)
  covered : ∀ t, Hit f t → ∃ n ∈ o.passes, t = τ n ∧
    t ∈ Icc ((dates n).1:ℝ) ((dates n).2:ℝ)
  unique : ∀ n, o.passes = [n] → ∀ t, Hit f t ↔ t = τ n

theorem correct (H : Signal p) (hf : lookup X Δ = some o) (hk : |k-X| ≤ (Δ:ℝ)) :
    Correct o F.D F.f F.date := by
  obtain ⟨hl,rfl⟩ := domain hf hk
  have G := H.diagram F hl
  have q := report (Curve.constant H.one) F
  have hb := enclosure hk G
  refine ⟨?_,G.ordered,G.passes,G.attained,hb,fun _ => candidates hk G,?_⟩
  · intro u hu
    have hr := hb.1.trans (le_time F.f hu)
    refine ⟨(q.motion u hu).1,hr,?_⟩
    intro hp
    have hv : 0 < ((issue X Δ).lo:ℝ) := by exact_mod_cast hp
    by_contra hx
    have he := (pass_zero q hu).mpr ((q.contact _ hu).mp hx)
    exact (hv.trans_le hr).ne he.symm
  intro n hn
  have hh : ∀ t, Hit F.f t → t = F.date n := by
    intro u hu
    obtain ⟨i,hi,rfl,_⟩ := candidates hk G hu
    rw [hn,List.mem_singleton] at hi
    exact congrArg F.date hi
  obtain ⟨u,hu⟩ := G.attained
  have he : Hit F.f (F.date n) := (hh u hu) ▸ hu
  exact fun t => ⟨hh t,fun ht => ht.symm ▸ he⟩

theorem verifies (H : Signal p) (hf : lookup X Δ = some o) (hk : |k-X| ≤ (Δ:ℝ)) :
    (∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧ Correct o D f τ) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f → ∃ τ, Correct o D f τ := by
  have ha := zone_allowed (domain hf hk).1
  let g := Curve.constant H.one
  obtain ⟨S⟩ := g.pull ha
  refine ⟨⟨_,_,_,S.trial.run,correct S H hf hk⟩,?_⟩
  intro D f hl
  obtain ⟨T,rfl,rfl⟩ := from_launch g ha hl
  exact ⟨_,correct T H hf hk⟩

end Lookup

end Tidal.Shooting.Precise

end ThreeBody.Space
