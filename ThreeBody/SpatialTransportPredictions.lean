module

public import ThreeBody.SpatialTransportRankWide
public import ThreeBody.SpatialTransportRankSharp
public import ThreeBody.SpatialTransportRankDistant
public import ThreeBody.SpatialResponseResult

/-! # Fourteen simultaneous accuracy bounds under changes of velocity -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Extended
variable {b : Box} {gs : List Transport.Bundle} {l : ℝ}

/-- Every report in the high-precision study is the exact interval
used to compare the physical minimum with its polynomial. -/
structure Tested (l : ℝ) (b : Box) (M : Masses) (Q V : Triple3)
    (F : ℝ → Triple3) : Prop extends Ranked sharpStudy ⟨4,by decide⟩ 3 4 b M Q V F where
  comparison : ∃ σ, Nominal.Agreement F σ ∧ Quarter l F σ ∧
    Seven.Within (l/2) σ (Nominal.readings F σ)

/-- The multiplier and all other inputs may vary together. -/
theorem table_test (hc : sharpStudy.test gs = some b)
    (h : Around (1/2^144) l M Q V) : ∃! F, Tested l b M Q V F := by
  obtain ⟨f,hf,hu⟩ := rankSharp hc h.base
  have hp := hf.timeline
  change ∃ a u d : Fin 7 → ℝ,
    Surface.Profile f 0 ((12:ℚ):ℝ) Nominal.list sharpPorts a u d at hp
  push_cast at hp
  obtain ⟨a,u,d,hp⟩ := hp
  have hl : |l-1| ≤ 1/2^84 := h.range.trans (by norm_num)
  exact ⟨f,⟨hf,u,predictions hp.toEnumeration hl⟩,fun g hg => hu g hg.toRanked⟩

theorem table_speeds (hc : sharpStudy.test gs = some b) :
    ∀ l : ℝ, |l-1| ≤ 500*(1/2^144) →
      ∃! F, Tested l b Seven.masses Seven.initial (Seven.velocities l) F :=
  fun _ hl => table_test hc (Around.exact hl)

/-- The event count and the strict winner need much less precision. -/
theorem wide_speeds (hc : wideStudy.test gs = some b) :
    ∀ l : ℝ, |l-1| ≤ 500*(1/2^41) →
      ∃! F, Ranked wideStudy ⟨4,by decide⟩ 3 4 b
        Seven.masses Seven.initial (Seven.velocities l) F :=
  fun _ hl => rankWide hc (Around.exact hl).base

theorem distant_speeds (hc : distantStudy.test gs = some b) :
    ∀ l : ℝ, |l-1| ≤ 500*(1/2^62) →
      ∃! F, Ranked distantStudy ⟨8,by decide⟩ 15 12 b
        Seven.masses Seven.initial (Seven.velocities l) F :=
  fun _ hl => rankDistant hc (Around.exact hl).base

end Newton.Family

end ThreeBody.Space
