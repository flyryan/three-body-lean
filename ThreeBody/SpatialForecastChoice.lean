module

public import ThreeBody.SpatialForecastWindow

/-! # Which of two times attains the minimum -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Precise.Duel

open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps
open Lookup Reduce.Seven
open Tilt (mass initial)
open Tidal.BoundedPair (lengthAt)

variable {p k : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

/-- A two-value list, together with the distance comparison, determines
exactly which dates attain the all-time minimum, including equality. -/
theorem choose {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∃ t, Hit f t) (h : ∀ t, Hit f t → t = a ∨ t = b)
    (ha' : lengthAt f a < lengthAt f b ↔ c < k)
    (hb' : lengthAt f b < lengthAt f a ↔ k < c) (t : ℝ) :
    Hit f t ↔ (t = a ∧ c ≤ k) ∨ (t = b ∧ k ≤ c) := by
  have x := le_time f ha
  have y := le_time f hb
  constructor
  · intro ht
    rcases h t ht with rfl | rfl
    · exact .inl ⟨rfl,le_of_not_gt (fun hk => ((hb'.mpr hk).not_ge (ht.2.le.trans y)))⟩
    exact .inr ⟨rfl,le_of_not_gt (fun hk => ((ha'.mpr hk).not_ge (ht.2.le.trans x)))⟩
  obtain ⟨s,hs⟩ := he
  rintro (⟨rfl,hk⟩ | ⟨rfl,hk⟩)
  · refine ⟨ha,le_antisymm ?_ x⟩
    have hle := le_of_not_gt (mt hb'.mp hk.not_gt)
    rcases h s hs with rfl | rfl
    · exact hs.2.le
    exact hle.trans hs.2.le
  refine ⟨hb,le_antisymm ?_ y⟩
  have hle := le_of_not_gt (mt ha'.mp hk.not_gt)
  rcases h s hs with rfl | rfl
  · exact hle.trans hs.2.le
  exact hs.2.le

end Tidal.Shooting.Precise.Duel

end ThreeBody.Space
