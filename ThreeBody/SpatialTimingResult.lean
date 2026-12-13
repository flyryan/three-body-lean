module

public import ThreeBody.SpatialTimingShare
public import ThreeBody.SpatialCrossingPrefix

/-! # Eighty-one distinct events and the total time below the threshold -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {arr τ dep : Fin 27 → ℝ}

/-- A–B remains strictly above the threshold. The statement rules out
a tangency, which would not itself be a visit. -/
theorem clear_ab (hp : Surface.Profile F 0 49 twentySeven clock49 arr τ dep) :
    ∀ t ∈ Icc (0:ℝ) 49, 3/5 < distance F .ab t := by
  have hn : ∀ i : Fin 27, (twentySeven.get i).label ≠ .ab := by decide +kernel
  intro t ht
  rcases lt_trichotomy (distance F .ab t) (3/5) with h|h|h
  · obtain ⟨i,hi,_⟩ := (hp.inside t ht .ab).mp h
    exact (hn i hi.symm).elim
  · obtain ⟨i,hi,_⟩ := (hp.equal t ht .ab).mp h
    exact (hn i hi.symm).elim
  exact h

theorem earlier_crossings (hp : Surface.Profile F 0 49 twentySeven clock49 arr τ dep) :
    (Surface.contacts F 0 12).ncard = 14 ∧
    (Surface.contacts F 0 24).ncard = 26 := by
  have h₁ := crossing_before hp (by norm_num : ((12:ℚ):ℝ) ≤ 49) stops12
  have h₂ := crossing_before hp (by norm_num : ((24:ℚ):ℝ) ≤ 49) stops24
  push_cast at h₁ h₂
  exact ⟨h₁.trans (by decide +kernel),h₂.trans (by decide +kernel)⟩

/-- Numerical inputs disappear from the physical conclusion except for
the exact intervals in the entry, minimum and exit tables. -/
structure Schedule (F : ℝ → Triple3) (b : Box) : Prop extends Through49 F b where
  profile : ∃ a u d : Fin 27 → ℝ, Surface.Profile F 0 49 twentySeven clock49 a u d
  crossings : (Surface.contacts F 0 12).ncard = 14 ∧
    (Surface.contacts F 0 24).ncard = 26 ∧ (Surface.contacts F 0 49).ncard = 54
  events : (Surface.events F 0 49).ncard = 81
  strictlyApart : ∀ t ∈ Icc (0:ℝ) 49, 3/5 < distance F .ab t
  spent : Durations F

theorem schedule49 {gs : List Panel} {b : Box} (h : profile49 gs = some b) :
    ∃! F, Schedule F b := by
  obtain ⟨f,hf,hu⟩ := stream49 (to_scan h)
  have hh : (problem 1).Flight (Enclosures.TestFlight.valid 1) univ f :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using hf.result.flight)
  unfold profile49 at h
  obtain ⟨_,⟨a,u,d,hp⟩,hc,he⟩ := Surface.fast_physical hh h
  push_cast at hp hc he
  have hb := earlier_crossings hp
  exact ⟨f,⟨hf,⟨a,u,d,hp⟩,⟨hb.1,hb.2,hc⟩,he,clear_ab hp,durations hp⟩,
    fun g hg => hu _ hg.toThrough49⟩

end Newton.Extended

end ThreeBody.Space
