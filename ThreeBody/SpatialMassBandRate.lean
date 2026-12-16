module

public import ThreeBody.SpatialMassBandOrder

/-! # A quantitative increase in the allowable offset -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

open Rarity.Hull

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
lemma reverse_box : ((Opt.eval eqn).dr+32*unitF).above=true := by decide +kernel

lemma change_rate (hr : r∈Icc (94/100:ℝ) 1) (hs : s∈Icc (94/100:ℝ) 1)
    (h : Hot t d) (hrs : r≤s) :
    -(32*fScale)*(s-r)≤firstForm s t d - firstForm r t d := by
  obtain ⟨b,hb,he⟩ := (in_box hr hs (w:=3/10) (by constructor <;> norm_num) h h eqn).vertical
  rw [Opt.Jet.val_real,eqn_value,eqn_value] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [(plus_ok hb (times_ok (num 32) unitF_ok)).above reverse_box])
    (sub_nonneg.mpr hrs)

lemma midway (g : Opt.Site r t d) (j : Opt.Site r u v) (hn : ¬(t=u ∧ d=v)) :
    ∃ s>r, Opt.Site s ((t+u)/2) ((d+v)/2) ∧ square (t-u) (d-v)≤128*(s-r) := by
  obtain ⟨s,hs,hg⟩ := g.midpoint j hn
  refine ⟨s,hs,hg,?_⟩
  have a := change_rate g.mass hg.mass hg.region hs.le
  have b := gain g j (p:=1/2) (by norm_num) (by norm_num)
    (x:=(t+u)/2) (y:=(d+v)/2) (by ring) (by ring)
  apply le_of_mul_le_mul_left _ fScale_pos
  linarith only [a,b,hg.equation]

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
