module

public import ThreeBody.SpatialLongTotals

/-! # The two extended forecasts from the original positions and velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {b : Box} {gs : List Panel}

/-- The first twenty labels alternate B–C and A–C. Next, A–C
comes close two more times in succession. -/
theorem alternating : ∀ j : Fin 27, j.val < 20 →
    (twentySeven.get j).label = if j.val % 2 = 0 then .bc else .ac := by decide +kernel

noncomputable def CloseVisits (F : ℝ → Triple3) (e : ℝ) :=
  connectedComponentIn (CloseTimes F 0 e) '' CloseTimes F 0 e

structure Through24 (F : ℝ → Triple3) (b : Box) : Prop where
  result : Result time24 (1/10^24) (1/10^23) F b
  earlier : History F 24
  by_pair : Totals F 24 6 7
  intervals : (CloseVisits F 24).ncard = 13

structure Through49 (F : ℝ → Triple3) (b : Box) : Prop where
  result : Result time49 (1/10^50) (1/10^50) F b
  earlier : History F 49
  by_pair : Totals F 49 15 12
  turns : (Turns F 0 49).ncard = 27
  intervals : (CloseVisits F 49).ncard = 27
  succession : ∃ τ : Fin 27 → ℝ, Episodes F 0 49 twentySeven τ ∧
    (∀ j : Fin 27, j.val < 20 → Visit F (if j.val % 2 = 0 then .bc else .ac) (τ j)) ∧
    (∀ j : Fin 27, 19 ≤ j.val → j.val ≤ 21 → Visit F .ac (τ j))

theorem run24 (hc : accept time24 gs = some b) : ∃! F, Through24 F b := by
  obtain ⟨F,hr,hu⟩ := (full hc).unique
  have ht : (time24.finish:ℝ) = 24 := by norm_num [time24]
  have hb := (full hc).totals hr split24
  have hv := hr.visits
  rw [ht] at hb
  unfold during at hv
  rw [ht] at hv
  exact ⟨F,⟨hr,history24 hr,hb,hv⟩,fun _ hg => hu _ hg.result⟩

theorem run49 (hc : precise time49 gs = some b) : ∃! F, Through49 F b := by
  obtain ⟨F,hr,hu⟩ := (fine hc).unique
  have ht : (time49.finish:ℝ) = 49 := by norm_num [time49]
  have hb := (fine hc).totals hr split49
  have hv := hr.visits
  have hn := hr.turns
  obtain ⟨τ,he,_⟩ := hr.history
  unfold during at hv
  rw [ht] at hb hv hn he
  refine ⟨F,⟨hr,history49 hr,hb,hn,hv,τ,he,?_,?_⟩,fun _ hg => hu _ hg.result⟩
  · intro j hj
    exact ((he.exact_iff _ _).mpr ⟨j,alternating j hj,rfl⟩).2
  intro j hj hk
  exact ((he.exact_iff _ _).mpr ⟨j,repeated j hj hk,rfl⟩).2

/-- The streaming algorithm suffices for all conclusions. -/
theorem stream49 (hc : streamed time49 gs = some b) : ∃! F, Through49 F b :=
  run49 (streamed_ok hc)

end Newton.Extended

end ThreeBody.Space
