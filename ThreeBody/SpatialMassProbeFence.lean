module

public import ThreeBody.SpatialMassProbeThird

/-! # Four boundaries control all integer splits of a given total -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassProbe
open Rarity.Arc Rarity.Opt Rarity.MassBand
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}

open Transfer (part)
variable {l u : ℕ}

structure Fence (q : ℝ) (n l u : ℕ) : Prop where
  positive : 0<n
  starts : 0<l
  ordered : l≤u
  ends : 2*u<n
  marks : ∃ s t, Window q s t ∧
    part n (l-1)<s ∧ s<part n l ∧ part n u<t ∧ t<part n (u+1)

lemma Inside.opens (h : Inside q z) (hq : q≤MassBand.cap) : ∃ s t, Window q s t := by
  obtain ⟨k,hk⟩ := best
  have hu := unequal h.1 (show 0<1-z by linarith only [h.2.1])
    (show z≠1-z by linarith only [h.2.1])
  obtain ⟨s,t,g,_⟩ := MassBand.window hk ((hk.le hu).trans_lt h.2.2) hq
  exact ⟨s,t,g⟩

lemma build (hn : 0<n) (hl : 0<l) (hu : l≤u) (hq : q≤MassBand.cap)
    (a : Outside q (part n (l-1))) (b : Inside q (part n l))
    (c : Inside q (part n u)) (d : Outside q (part n (u+1))) :
    Fence q n l u := by
  obtain ⟨s,t,g⟩ := b.opens hq
  have hv := b.locate g
  have hw := c.locate g
  have hx := Transfer.part_mono n (Nat.sub_le l 1)
  have hy := Transfer.part_mono n (Nat.le_succ u)
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  refine ⟨hn,hl,hu,?_,s,t,g,(a.locate g).resolve_right (hx.trans_lt hv.2).not_gt,
    hv.1,hw.2,(d.locate g).resolve_left (hw.1.trans_le hy).not_gt⟩
  have hz := c.2.1
  rw [part,div_lt_iff₀ hp] at hz
  exact_mod_cast (show 2*(u:ℝ)<n by linarith only [hz])

lemma Fence.indices (g : Fence q n l u) (hm : ratio (heaviest M)=q)
    (hx : fractionOf M=part n j) : price M 18 ↔ l≤j ∧ j≤u := by
  obtain ⟨s,t,h,ha,hb,hc,hd⟩ := g.marks
  rw [(h.physical hm).2,hx]
  constructor
  · rintro ⟨hs,ht⟩
    constructor
    · by_contra! he
      exact ha.not_ge (hs.trans (Transfer.part_mono n (by omega)))
    by_contra! he
    exact hd.not_ge ((Transfer.part_mono n (by omega)).trans ht)
  rintro ⟨h₁,h₂⟩
  exact ⟨hb.le.trans (Transfer.part_mono n h₁),(Transfer.part_mono n h₂).trans hc.le⟩

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
