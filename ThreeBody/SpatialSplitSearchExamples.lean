module

public import ThreeBody.SpatialSplitSearchClassify

/-! # The exact calculator answers and query limits for the three million-unit examples -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

lemma sample {a : ℕ} (ha : 1000000≤a) (hb : a*94006≤1100000*1000000)
    (g : Fence ((a:ℝ)/10^6) 1000000 L H) :
    (solve a 1000000).count=H+1-L ∧ (solve a 1000000).trace.length≤39 := by
  have hn : 2≤1000000 := by decide
  have hd : 1000000≤10^60 := by decide
  have hr : ((1000000:ℕ):ℝ)≤((a:ℚ):ℝ) := by exact_mod_cast ha
  have hc : ((a:ℚ):ℝ)/((1000000:ℕ):ℝ)≤MassBand.cap := by
    have hi : (a:ℝ)*94006≤1100000*1000000 := by exact_mod_cast hb
    norm_num [MassBand.cap,floorLevel]
    linarith only [hi]
  refine ⟨?_,(calls hn hd hr hc).cost.trans (by decide)⟩
  have hp : 1≤(a:ℝ)/10^6 := by
    apply (le_div_iff₀ (by positivity)).mpr
    norm_num
    exact ha
  rw [←exact_count hn hd hr hc one_pos one_pos]
  convert g.count one_pos one_pos hp using 3
  norm_num

theorem million_answers :
    (solve 11701288 1000000).count=6 ∧ (solve 11701288 1000000).trace.length≤39 ∧
    (solve 11701300 1000000).count=78 ∧ (solve 11701300 1000000).trace.length≤39 ∧
    (solve 11701380 1000000).count=214 ∧ (solve 11701380 1000000).trace.length≤39 := by
  obtain ⟨ha,hb⟩ := sample (L:=486176) (H:=486181) (a:=11701288) (by decide) (by decide) (by simpa using marks6)
  obtain ⟨hc,hd⟩ := sample (L:=486140) (H:=486217) (a:=11701300) (by decide) (by decide) (by simpa using marks78)
  obtain ⟨he,hf⟩ := sample (L:=486072) (H:=486285) (a:=11701380) (by decide) (by decide) (by simpa using marks214)
  exact ⟨ha,hb,hc,hd,he,hf⟩

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
