module

public import ThreeBody.FlatSources

/-! # No new collision records occur on the boundary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open Hill Binary

def point (A : Axes E) (X : Domain E M h) : graph A M h := ⟨_,entry_mem A X⟩

theorem old_finish (x : graph A M h) (he : finish x = firstMap X) :
    source x = X.val := by
  obtain ⟨f,hf⟩ := sequence_of x.property
  have ht : Tendsto (fun n => firstMap (f n)) atTop (𝓝 (finish x)) := hf.snd_nhds.snd_nhds
  rw [he] at ht
  exact tendsto_nhds_unique hf.fst_nhds (inverse_continuous ht)

theorem old_source (hh : 0 < h) (x : graph A M h) (he : source x = X.val) :
    x = point A X := (source_embedding A M hh).injective he

theorem interior_iff (hh : 0 < h) (x : graph A M h) :
    finish x ∈ possible E M h ↔ source x ∈ releases E M h := by
  constructor
  · rintro ⟨X,hX⟩
    exact ⟨X,(old_finish x hX.symm).symm⟩
  rintro ⟨X,hX⟩
  rw [old_source hh x hX.symm]
  exact ⟨X,rfl⟩

theorem triangle_iff (hh : 0 < h) (x : graph A M h) :
    source x ∈ releases E M h ↔ triangle (A.render (source x)) := by
  refine ⟨?_,ordinary_input hh x⟩
  rintro ⟨X,hX⟩
  rw [← hX]
  exact (Slice.rank X A).1

theorem all_singular (A : Axes E) (M : Masses) (hh : 0 < h)
    (hs : s ∈ lineSet) (hn : ¬ Hill.positive s) : s ∈ possible E M h := by
  rcases s with ⟨x,y,z⟩
  obtain ⟨hs,hx,hy,hz⟩ := hs
  simp only [OnLine,Hill.positive] at hs hx hy hz hn
  have hw : (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (x = 0 ∧ 0 < y ∧ z = y) ∨ (y = 0 ∧ 0 < x ∧ z = x) ∨ (z = 0 ∧ 0 < x ∧ y = x) := by
    grind (splits := 24)
  rcases hw with ⟨rfl,rfl,rfl⟩|⟨rfl,hy,rfl⟩|⟨rfl,hx,rfl⟩|⟨rfl,hx,rfl⟩
  · exact ⟨_,origin_hit A M hh⟩
  · exact (all_binary A M hh hy).1.exists
  · exact (all_binary A M hh hx).2.1.exists
  exact (all_binary A M hh hx).2.2.exists

theorem added_ordinary (hh : 0 < h) (x : graph A M h) (hx : source x ∉ releases E M h) :
    Hill.positive (finish x) ∧ h < Hill.potential M (finish x) := by
  have hp : Hill.positive (finish x) := by
    by_contra hn
    exact hx ((interior_iff hh x).mp (all_singular A M hh (final_line x) hn))
  exact ⟨hp,above_energy hh x hp⟩

theorem frontier_iff (hh : 0 < h) (x : graph A M h) :
    finish x ∈ closure (possible E M h) \ possible E M h ↔ lineup (A.render (source x)) := by
  have hm : finish x ∈ closure (possible E M h) := by
    rw [← finishes A M hh]
    exact mem_range_self x
  rw [Set.mem_sdiff _,interior_iff hh x,triangle_iff hh x,line_iff,and_iff_right hm]

end Edge

end ThreeBody.Release
