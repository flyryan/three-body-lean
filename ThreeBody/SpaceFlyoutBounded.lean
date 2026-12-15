module

public import ThreeBody.SpaceFlyoutFind

/-! # Characterizing linear escape with a bounded pair for every energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
variable (H : Journey M e D f)
include H

/-- All energies. A single strict observation is necessary and sufficient
for linear separation of A from a pair of bounded diameter. -/
theorem observed_iff :
    Outcome D f ↔ ∃ t ∈ D, Signal M e f t := by
  refine ⟨fun i => i.observation H.toFlight,?_⟩
  rintro ⟨t,ht,hi⟩
  exact hi.outcome H ht

/-- In the positive case the test eventually stays true, including
at every subsequent collision of the inner pair. -/
theorem eventual_iff :
    Outcome D f ↔ ∀ᶠ t in atTop, t ∈ D ∧ Signal M e f t := by
  refine ⟨fun i => ?_,fun he => (observed_iff H).mpr he.exists⟩
  obtain ⟨t,ht,hi⟩ := (observed_iff H).mp i
  obtain ⟨_,_,h⟩ := hi.departure H ht
  exact h.eventual

theorem integer_iff :
    Outcome D f ↔ ∃ n : ℕ, (n:ℝ) ∈ D ∧ Signal M e f n := by
  refine ⟨fun i => ?_,?_⟩
  · exact (tendsto_natCast_atTop_atTop.eventually ((eventual_iff H).mp i)).exists
  rintro ⟨n,hn,hi⟩
  exact hi.outcome H hn

/-- At nonnegative energy the only extra hypothesis on the relative motion
of A is forward existence. -/
theorem nonnegative_iff (he : 0 ≤ e) : Outcome D f ↔ Confined D f :=
  ⟨Outcome.confined,fun i => (observed_iff H).mpr (i.observation H.toFlight he)⟩

/-- At negative energy linear separation by itself keeps BC bounded. -/
theorem negative_iff (he : e < 0) : Outcome D f ↔ Ejection.Ejected D f := by
  refine ⟨And.left,fun i => ⟨i,?_⟩⟩
  have h := Ejection.short_of_negative M he
  obtain ⟨T,hT,j⟩ := (Ejection.observed_iff H h).mp i
  obtain ⟨_,_,hx⟩ := Ejection.Signal.exit j H h hT
  exact ⟨T,_,h.pos,hx.pair_bound⟩

/-- If the energy is nonnegative and the pair is eventually confined, the
linear speed estimate is strict relative to the total energy threshold. -/
theorem nonnegative_escape (he : 0 ≤ e) (h : Confined D f) :
    ∃ T L v, 0 < v ∧ 2*e < outerMass M*v^2 ∧ Tail M e L D f T v := by
  obtain ⟨T,hT,hi⟩ := h.observation H.toFlight he
  obtain ⟨v,_,ht⟩ := hi.departure H hT
  exact ⟨T,_,v,ht.pace,ht.extra,ht⟩

end BoundedPair
end Tidal

end ThreeBody.Space
