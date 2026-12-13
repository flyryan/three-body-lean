module

public import ThreeBody.SpatialVisitDuration

/-! # Exact rational bounds for the total close time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

open MeasureTheory

variable {F : ℝ → Triple3} {s e : ℝ} {ms : List Report} {ws : Fin ms.length → Surface.Ports}
  {arr τ dep : Fin ms.length → ℝ}

/-- Add the smallest possible duration of each visit, using its
latest possible entry and its earliest possible exit. -/
def shortSum {n : ℕ} (w : Fin n → Surface.Ports) :=
  ∑ i, ((w i).c - (w i).b)

/-- The opposite endpoints give an upper bound. -/
def longSum {n : ℕ} (w : Fin n → Surface.Ports) :=
  ∑ i, ((w i).d - (w i).a)

theorem time_between (hp : Surface.Profile F s e ms ws arr τ dep)
    (hne : 0 < ms.length) : duration F s e ∈ Ioo (shortSum ws:ℝ) (longSum ws:ℝ) := by
  have hn : (Finset.univ : Finset (Fin ms.length)).Nonempty :=
    ⟨⟨0,hne⟩,Finset.mem_univ _⟩
  rw [duration_eq hp]
  unfold shortSum longSum
  push_cast
  constructor
  · exact Finset.sum_lt_sum_of_nonempty hn (fun i _ =>
      sub_lt_sub (hp.exits i).1 (hp.entries i).2)
  exact Finset.sum_lt_sum_of_nonempty hn (fun i _ =>
    sub_lt_sub (hp.exits i).2 (hp.entries i).1)

def totalTicks : ℕ := 52359228802024249609678767298230571

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem ticks :
    shortSum clock49 = ((totalTicks:ℚ)-54)/10^34 ∧
    longSum clock49 = ((totalTicks:ℚ)+54)/10^34 := by decide +kernel

theorem clock_bound {u v w : Fin 27 → ℝ}
    (hp : Surface.Profile F 0 49 twentySeven clock49 u v w) :
    |duration F 0 49 - (totalTicks:ℝ)/10^34| < (54:ℝ)/10^34 := by
  have h := time_between hp (by decide)
  change duration F 0 49 ∈ Ioo (shortSum clock49:ℝ) (longSum clock49:ℝ) at h
  rw [ticks.1,ticks.2] at h
  push_cast at h
  rw [abs_lt]
  constructor <;> linarith only [h.1,h.2]

end Newton.Extended

end ThreeBody.Space
