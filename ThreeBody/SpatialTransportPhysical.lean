module

public import ThreeBody.SpatialTransportStudy

/-! # A simultaneous forecast for all 22 independent errors -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

variable {b : Box} {bs : List Transport.Bundle} {s : Study}

structure Solution (s : Study) (b : Box) (M : Masses) (Q V : Triple3) (F : ℝ → Triple3) : Prop
    extends Outcome s.job b M Q V F where
  sharp : Forecast univ F b s.job.stop s.job.floor s.position s.job.tolerance

/-- A single successful sequence of signed error estimates and event
checks suffices for every combination of twenty-two real input changes. -/
theorem Study.uniform (hc : s.test bs = some b) (h : Cube (s.job.radius:ℝ) M Q V) :
    ∃! F, Solution s b M Q V F := by
  unfold Study.test at hc
  split at hc
  · rename_i hj
    obtain ⟨_,hr,he⟩ := hj
    obtain ⟨f,hf,hu⟩ := h.unique hr
    have hs := h.data.at_seed hr hf
    have hn := h.constants.near hr
    obtain ⟨hp,⟨a,u,d,hv⟩,hm,ht⟩ := Transport.physical reference hn hf hs hc
    have hq : Forecast univ f b s.job.stop s.job.floor s.job.tolerance s.job.tolerance :=
      ⟨hp.1,hp.2.1.trans_le (by exact_mod_cast he),hp.2.2⟩
    exact ⟨f,⟨⟨hf,hq,⟨a,u,d,hv⟩,Extended.turns_card hv.toEnumeration,
      hv.toEpisodes.card,hm,ht⟩,hp⟩,fun g hg => hu g hg.flight⟩
  contradiction

end Newton.Family

end ThreeBody.Space
