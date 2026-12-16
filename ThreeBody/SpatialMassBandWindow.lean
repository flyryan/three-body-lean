module

public import ThreeBody.SpatialMassBandRatio

/-! # Two unique moving endpoints in the fraction of lighter mass -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

/-- The two endpoints are expressed as shares of the combined lighter masses. -/
structure Window (q s t : ℝ) : Prop where
  pos : 0<q
  bound : q≤cap
  reaches : ∃ x y, Roots (11/q) x y ∧ s=toShare x ∧ t=toShare y

theorem window (h : Best k) (hp : onset k<q) (hq : q≤cap) :
    ∃ s t, Window q s t ∧ s<toShare k ∧ toShare k<t := by
  have hq' : 0<q := by linarith only [h.bounds.1,hp]
  obtain ⟨x,y,g,hx,hy⟩ := roots (lower hq' hq) h ((strict h.curve hq').mp hp)
  exact ⟨_,_,⟨hq',hq,x,y,g,rfl,rfl⟩,share_strict g.low hx,share_strict h.curve hy⟩

lemma Window.unique (g : Window q s t) (j : Window q u v) : s=u ∧ t=v := by
  obtain ⟨x,y,g',rfl,rfl⟩ := g.reaches
  obtain ⟨a,b,j',rfl,rfl⟩ := j.reaches
  obtain ⟨rfl,rfl⟩ := g'.unique j' (lower g.pos g.bound)
  exact ⟨rfl,rfl⟩

lemma Window.grows (g : Window q s t) (j : Window r u v) (h : q<r) :
    u<s ∧ t<v := by
  obtain ⟨x,y,g',rfl,rfl⟩ := g.reaches
  obtain ⟨a,b,j',rfl,rfl⟩ := j.reaches
  have hi : 11/r<11/q := div_lt_div_of_pos_left (by norm_num) g.pos h
  obtain ⟨hk,hl⟩ := j'.nested g' (lower j.pos j.bound) hi
  exact ⟨share_strict j'.low hk,share_strict g'.high hl⟩

lemma Window.range (g : Window q s t) :
    48/100<s ∧ s<t ∧ t<49/100 := by
  obtain ⟨x,y,hx,rfl,rfl⟩ := g.reaches
  refine ⟨share_left hx.low (by norm_num) ?_,share_strict hx.low hx.gap,
    share_right hx.high (by norm_num) ?_⟩
  · linarith only [hx.left]
  linarith only [hx.right]

lemma Window.bracket (g : Window q s t) (hb : 0<b) (hc : 0<c) (hn : b≠c) :
    (onset (parameter b c)≤q ↔ s≤lighter b c ∧ lighter b c≤t) ∧
    (onset (parameter b c)<q ↔ s<lighter b c ∧ lighter b c<t) := by
  obtain ⟨x,y,hx,rfl,rfl⟩ := g.reaches
  exact within hx g.pos g.bound hb hc hn

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
