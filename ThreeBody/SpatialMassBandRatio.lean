module

public import ThreeBody.SpatialMassBandStrip

/-! # Translating the transition equations into physical ratios -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

def cap : ℝ := 11/floorLevel

lemma cap_bounds : (1170138:ℝ)/100000<cap ∧ cap<117014/10000 := by
  norm_num [cap,floorLevel]

lemma base (h : Best k) : floorLevel<summit k :=
  Opt.Point.ranges.1.trans_lt (Opt.Point.lower h)

lemma cap_range (h : Best k) : onset k<cap :=
  div_lt_div_of_pos_left (by norm_num) floor_pos (base h)

lemma lower (hp : 0<q) (hq : q≤cap) : floorLevel≤11/q := by
  rw [le_div_iff₀ hp,mul_comm]
  exact (le_div_iff₀ floor_pos).mp hq

lemma first (hk : 1<k) (hq : 0<q) :
    onset k≤q ↔ 11/q≤summit k := by
  rw [onset,div_le_iff₀ (summit_pos hk),div_le_iff₀ hq,mul_comm q]

lemma strict (hk : 1<k) (hq : 0<q) :
    onset k<q ↔ 11/q<summit k := by
  rw [onset,div_lt_iff₀ (summit_pos hk),div_lt_iff₀ hq,mul_comm q]

lemma within (g : Roots (11/q) x y) (hp : 0<q) (hq : q≤cap)
    (hb : 0<b) (hc : 0<c) (hn : b≠c) :
    (onset (parameter b c)≤q ↔ toShare x≤lighter b c ∧ lighter b c≤toShare y) ∧
    (onset (parameter b c)<q ↔ toShare x<lighter b c ∧ lighter b c<toShare y) := by
  have hx := split_cmp hb hc hn g.low
  have hy := split_cmp hb hc hn g.high
  have hk := unequal hb hc hn
  have hr := lower hp hq
  rw [first hk hp,strict hk hp,g.closed hr hk,g.strict hr hk,
    ←not_lt (a:=lighter b c) (b:=toShare x),hx.1,
    ←not_lt (a:=toShare y) (b:=lighter b c),hy.2.2,not_lt,not_lt,hx.2.2,hy.1]
  exact ⟨Iff.rfl,Iff.rfl⟩

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
