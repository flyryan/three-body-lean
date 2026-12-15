module

public import ThreeBody.SpatialForecastRule

/-! # A common time interval and a sharper distance for the midpoint -/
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

/-- Every minimizing pass over the whole rectangle is inside this common clock window. -/
theorem times {τ : ℕ → ℝ} (h : Diagram k f τ) {t : ℝ} (ht : Hit f t) :
    t ∈ Ioo (308339458/10000) (308669339/10000) := by
  obtain ⟨n,hn,rfl,_⟩ := h.list t ht
  obtain ⟨hl,hu⟩ := (show n ∈ Icc 19629 19650 from hn)
  have h₁ : 19629 ≤ (n : ℝ) := by exact_mod_cast hl
  have h₂ : (n : ℝ) ≤ 19650 := by exact_mod_cast hu
  exact ⟨by linarith only [h₁,(h.dates n).1],by linarith only [h₂,(h.dates n).2]⟩

theorem range (H : Signal p) (hk : k ∈ zone)
    (h : MaximalFlight mass initial (Tilt.velocity p k) D f) :
    (∃ t, Hit f t) ∧ ∀ t, Hit f t → t ∈ Ioo (308339458/10000) (308669339/10000) := by
  obtain ⟨τ,hτ⟩ := (H.all hk).2 _ _ h
  exact ⟨hτ.attained,fun _ => times hτ⟩

/-- A direct use of the interval reader sharpens the midpoint lower and upper bounds. -/
theorem center_size (H : Signal p)
    (h : MaximalFlight mass initial (Tilt.velocity p middle) D f) :
    minimum f ∈ Ioo (58/10^30) (73/10^30) := by
  obtain ⟨o,ho,hl,hu,_⟩ := check_ok central
  have hk : |middle-((-(18031521/10^13):ℚ):ℝ)| ≤ ((0:ℚ):ℝ) := by
    norm_num [middle]
  obtain ⟨_,hh⟩ := (verifies H ho hk).2 _ _ h
  have ha : ((58/10^30 : ℚ) : ℝ) < (o.lo : ℝ) := by exact_mod_cast hl
  have hb : (o.hi : ℝ) < ((73/10^30 : ℚ) : ℝ) := by exact_mod_cast hu
  push_cast at ha hb
  exact ⟨ha.trans_le hh.enclosed.1,hh.enclosed.2.trans_lt hb⟩

end Tidal.Shooting.Precise.Duel

end ThreeBody.Space
