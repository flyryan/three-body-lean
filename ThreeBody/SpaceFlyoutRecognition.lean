module

public import ThreeBody.SpaceFlyoutHyperbolic

/-! # Recognition of escape from a single successful observation at integer time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

variable (H : MaximalFlight M Q V D f)
include H

/-- The test is sufficient whenever it succeeds and eventually necessary.
The equivalence is specifically for a linearly receding mass and a pair
that stays in a compact annulus on a complete future tail. -/
theorem eventual_iff :
    Hyperbolic M D f ↔ ∀ᶠ t in atTop, t ∈ D ∧ Test M (f t) (deriv f t) := by
  refine ⟨fun h => h.surge.eventually H,fun h => ?_⟩
  obtain ⟨t,ht,hg⟩ := h.exists
  exact hg.hyperbolic ht H

theorem observed_iff :
    Hyperbolic M D f ↔ ∃ t ∈ D, 0 ≤ t ∧ Test M (f t) (deriv f t) := by
  constructor
  · intro h
    obtain ⟨t,ht,hm,hg⟩ := ((eventually_ge_atTop 0).and ((eventual_iff H).mp h)).exists
    exact ⟨t,hm,ht,hg⟩
  rintro ⟨t,ht,_,hg⟩
  exact hg.hyperbolic ht H

theorem schedule_iff {σ : ℕ → ℝ} (hs : Tendsto σ atTop atTop) :
    Hyperbolic M D f ↔ ∃ n, σ n ∈ D ∧ Test M (f (σ n)) (deriv f (σ n)) := by
  refine ⟨fun h => (hs.eventually ((eventual_iff H).mp h)).exists,?_⟩
  rintro ⟨n,ht,hg⟩
  exact hg.hyperbolic ht H

/-- Sampling at integer times already suffices. The membership condition
is essential for a partial flight. No unbounded-time negative test follows. -/
theorem integer_iff :
    Hyperbolic M D f ↔ ∃ n : ℕ, (n : ℝ) ∈ D ∧ Test M (f n) (deriv f n) :=
  schedule_iff H tendsto_natCast_atTop_atTop

/-- The auxiliary length, weight, velocity and angular reserves can be
eliminated altogether when the observation time is free. -/
theorem tidal_iff :
    Hyperbolic M D f ↔ ∃ t ∈ D, 0 ≤ t ∧ ∃ b : Bounds M, b.Check (f t) (deriv f t) := by
  constructor
  · intro h
    obtain ⟨t,ht,hu,hg⟩ := (observed_iff H).mp h
    exact ⟨t,ht,hu,hg.check⟩
  rintro ⟨t,ht,_,b,hb⟩
  exact future_hyperbolic (hb.future ht H)

theorem surge_iff : Hyperbolic M D f ↔ Surge M D f :=
  ⟨Hyperbolic.surge,fun h => (eventual_iff H).mpr (h.eventually H)⟩

/-- A trajectory with a compact binary that never exhibits this type
of escape has an explicit parabolic upper bound on every time interval.
The coefficient squared is (9/2) G (m₁+m₂+m₃). -/
theorem ceiling (hh : ¬ Hyperbolic M D f) (ha : Annulus f D T a B)
    (hs : T ≤ s) (ht : s ≤ t) :
    height (gap M f B t) ≤ height (gap M f B s) + slope M * (t-s) := by
  rcases ht.eq_or_lt with rfl|hl
  · simp
  exact le_of_not_gt (fun he => hh <| (surge_iff H).mpr ⟨_,_,_,_,_,ha,hs,hl,he⟩)

/-- A check at a nonnegative time certifies a whole interval of ordinary
future motion. Earlier isolated contacts may occur. -/
theorem witness_future (hh : Hyperbolic M D f) :
    ∃ n : ℕ, (n:ℝ) ∈ D ∧ ∃ b : Bounds M, b.Future f D n := by
  obtain ⟨n,ht,hc⟩ := (integer_iff H).mp hh
  exact ⟨n,ht,hc.future ht H⟩

end Detection

end Tidal

end ThreeBody.Space
