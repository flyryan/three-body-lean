module

public import ThreeBody.SpatialLongScan
public import ThreeBody.SpatialTurnCounts
public import ThreeBody.SpatialGlobalClosest

/-! # What either check guarantees about the unique physical trajectory -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {b : Box} {eQ eV : ℚ} {gs : List Panel} {plan : Survey}

noncomputable def during (plan : Survey) (F : ℝ → Triple3) :=
  CloseTimes F 0 plan.finish

/-- Deductions about all three physical distances, the number of
local minima, their timing and the whole set of close times. -/
structure Result (plan : Survey) (eQ eV : ℚ) (F : ℝ → Triple3) (b : Box) : Prop where
  flight : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) univ F
  separation : ∀ t ∈ Icc (0:ℝ) plan.finish, Apart (F t) (1/2500)
  position : ‖F plan.finish - Search.realize b.q‖ < (eQ:ℝ)
  velocity : ‖deriv F plan.finish - Search.realize b.v‖ < (eV:ℝ)
  turns : (Turns F 0 plan.finish).ncard = plan.marks.length
  times : (Prod.snd '' Turns F 0 plan.finish).ncard = plan.marks.length
  visits : Set.ncard (connectedComponentIn (during plan F) '' during plan F) = plan.marks.length
  history : ∃ τ, Episodes F 0 plan.finish plan.marks τ ∧
    ∀ i, Wins plan.marks i → ClosestOn F 0 plan.finish (plan.marks.get i).label (τ i)

theorem Passed.result (hc : Passed plan eQ eV gs b)
    (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) univ F) :
    Result plan eQ eV F b := by
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) univ F :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using H)
  obtain ⟨hd,hx,hv⟩ := verify_ok hf hc.path
  obtain ⟨τ,he⟩ := exact_count hf hc.path hc.census
  have W := windows hf hc.path he hc.clear
  have hl := W.safe 0
  have hr := W.safe (Fin.last plan.marks.length)
  rw [W.first] at hl
  rw [W.last] at hr
  have hepi := W.episodes
  have hh : (↑((1:ℚ)/2500) : ℝ) = 1/2500 := by norm_num
  rw [hh] at hd
  exact ⟨H,fun t ht => (hd t (Icc_subset_uIcc ht)).2,hx,hv,turns_card he,turns_times he,
    hepi.card,τ,hepi,fun _ hw => closestOn hepi hl hr hw⟩

theorem Passed.unique (hc : Passed plan eQ eV gs b) :
    ∃! F, Result plan eQ eV F b := by
  obtain ⟨f,_,H,_⟩ := Enclosures.TestFlight.at_twelve
  exact ⟨f,hc.result H,fun g hg => funext (fun t => (hg.flight.unique H).2 (mem_univ t))⟩

end Newton.Extended

end ThreeBody.Space
