module

public import ThreeBody.SpatialForecastDates

/-! # No single candidate suffices at this measurement precision -/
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

variable {c : ℝ} {τ : ℕ → ℝ}

theorem Answer.left (h : Answer c k D f τ) (hk : k < c) :
    ∀ t, Hit f t ↔ t = τ 19640 := by
  intro t
  rw [h.rule]
  simp only [hk.not_ge,hk.le,and_false,and_true,false_or]

theorem Answer.right (h : Answer c k D f τ) (hk : c < k) :
    ∀ t, Hit f t ↔ t = τ 19639 := by
  intro t
  rw [h.rule]
  simp only [hk.not_ge,hk.le,and_false,and_true,or_false]

theorem Answer.tie (h : Answer c c D f τ) :
    τ 19639 < τ 19640 ∧ ∀ t, Hit f t ↔ t = τ 19639 ∨ t = τ 19640 :=
  ⟨h.ordered (by decide), fun t => by simpa only [le_refl,and_true] using h.rule t⟩

/-- A measurement permitting the entire band cannot select just one index
that is right for every true input in it. Even the two endpoints disagree. -/
theorem cannot_choose (H : Signal p) (n : ℕ) :
    ∃ k ∈ ({reading-2/10^15,reading+2/10^15} : Set ℝ), k ∈ band ∧
    ∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧
      Answer (cut (Curve.constant H.one) 19639) k D f τ ∧ ¬Hit f (τ n) := by
  have a := inside H
  have he : ∀ x ∈ band, ∃ D f τ, MaximalFlight mass initial (Tilt.velocity p x) D f ∧
      Answer (cut (Curve.constant H.one) 19639) x D f τ := by
    intro x hx
    obtain ⟨_,ho,_⟩ := check_ok two
    obtain ⟨F⟩ := (Curve.constant H.one).pull (zone_allowed (domain ho (bounds hx)).1)
    exact ⟨_,_,_,F.trial.run,law H hx F⟩
  by_cases hn : n = 19640
  · have hr : reading+2/10^15 ∈ band := by norm_num [band,reading]
    obtain ⟨D,f,τ,h,H'⟩ := he _ hr
    refine ⟨_,by simp,hr,D,f,τ,h,H',fun ht => ?_⟩
    have x := H'.ordered.injective ((H'.right (by linarith only [a.2]) _).mp ht)
    omega
  have hl : reading-2/10^15 ∈ band := by norm_num [band,reading]
  obtain ⟨D,f,τ,h,H'⟩ := he _ hl
  exact ⟨_,by simp,hl,D,f,τ,h,H',fun ht =>
    hn (H'.ordered.injective ((H'.left (by linarith only [a.1]) _).mp ht))⟩

end Tidal.Shooting.Precise.Duel

end ThreeBody.Space
