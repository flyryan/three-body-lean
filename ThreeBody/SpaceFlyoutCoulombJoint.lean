module

public import ThreeBody.SpaceFlyoutCoulombReport

/-! # The two descriptions match on every two-cluster branch -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

def Match (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) :=
  ∃ m, Report M e D f m

lemma Match.unshift (h : Match (masses M) e D (rot f)) : Match M e D f := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,hm.unshift⟩

theorem close_escape (H : MaximalFlight M Q V D f) (h : Outcome D f) :
    Report M e D f (.hyperbolicElliptic M.m₁) := by
  obtain ⟨X,W,B,U,hx,hw,hv,ho,hu,_⟩ := universal H h
  obtain ⟨ha,hb⟩ := large_pair h.1
  obtain ⟨T,L,_,hl⟩ := h.2
  refine ⟨⟨.tight,.fast,.fast,⟨L,eventually_atTop.2 ⟨T,hl⟩⟩,ha,hb,rfl⟩,
    .bound (self M) (bound_mark H h),?_⟩
  exact Or.inl ⟨rfl,h,X,W,B,U,hx,hw,hv,ho,hu⟩

theorem remote_case (H : MaximalFlight M Q V D f) (j : Drifting.Remote M e D f) :
    Match M e D f := by
  by_cases h : Ejected D f
  · exact ⟨_,close_escape H ((nonpositive_iff j.law j.short.negative.le).mp h)⟩
  obtain ⟨ha,hb⟩ := slow_pair j h
  obtain ⟨d,hd,hr,_⟩ := j.ray h
  have hi : Shows f .tight := ⟨_,j.inner⟩
  refine ⟨.parabolicElliptic M.m₁,⟨.tight,.slow,.slow,hi,ha,hb,rfl⟩,
    .drift (self M) (j.drift_mark h),j.short.negative,?_⟩
  exact Or.inl ⟨rfl,hi,j.outside,j.settles h,j.parabolic h,d,hd,hr,j.aligned h hr⟩

theorem core_case (H : MaximalFlight M Q V D f) (j : Forward M e D f)
    (hf : Tendsto (score M e f) atTop atTop) (hc : Forward.Core M f) :
    Match M e D f := by
  rcases branch j hc hf with h|⟨g,hh⟩
  · exact ⟨_,close_escape H h⟩
  obtain ⟨he,hj,hw,hv,hy,hm⟩ := mixed_physical g hh
  obtain ⟨ha,hb⟩ := large_pair hj
  refine ⟨.hyperbolicParabolic M.m₁,⟨.slow,.fast,.fast,marginal_edge hm,ha,hb,rfl⟩,
    .mixed (self M) (mixed_mark j g hh),he,?_⟩
  exact Or.inl ⟨rfl,hj,hm,g.W,hw,hv,hy⟩

end Inertia

end Tidal.LongRange

end ThreeBody.Space
