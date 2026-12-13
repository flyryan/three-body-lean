module

public import ThreeBody.SpatialFlybyCheck

/-! # A complete two-encounter proof from fixed rational positions and velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Flythrough
open Enclosures

noncomputable def stopTime : ℝ := 17 / 10^6

/-- The full numerical hypothesis is discharged in the kernel. -/
theorem passes : ∃ b, verify input (17/10^6) (9/20) (1/1000) 2 path = some b ∧
    count (origin input) path reports = true ∧ splits reports stops (17/10^6) path = true := by
  have h := accepted
  simp only [accepts,Bool.and_eq_true,Option.isSome_iff_exists,result] at h
  obtain ⟨⟨⟨b,hb⟩,hc⟩,hs⟩ := h
  exact ⟨b,hb,hc,hs⟩

structure Confirmed (D : Set ℝ) (F : ℝ → Triple3) : Prop where
  flight : input.Flight valid D F
  separation : ∀ t ∈ Icc (0:ℝ) stopTime, t ∈ D ∧ Apart (F t) (9/20)
  visits : ∃ τ : Fin 2 → ℝ, Episodes F 0 stopTime reports τ
  components : Set.ncard (connectedComponentIn (CloseTimes F 0 stopTime) ''
    CloseTimes F 0 stopTime) = 2

theorem correct {D : Set ℝ} {F : ℝ → Triple3} (H : input.Flight valid D F) :
    Confirmed D F := by
  obtain ⟨_,hv,hc,hs⟩ := passes
  obtain ⟨τ,he⟩ := connected_count H hv hc hs
  have hd := (verify_ok H hv).1
  push_cast at hd he
  exact ⟨H,fun t ht => hd t (Icc_subset_uIcc ht),⟨τ,he⟩,he.card⟩

theorem two_visits : ∃ D F, Confirmed D F := by
  obtain ⟨D,F,H⟩ := input.flight valid
  exact ⟨D,F,correct H⟩

end Newton.Flythrough

end ThreeBody.Space
