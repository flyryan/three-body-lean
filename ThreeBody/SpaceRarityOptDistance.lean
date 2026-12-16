module

public import ThreeBody.SpaceRarityOptTotal

/-! # Certified objective and parameter errors without a stationary-point assumption -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}

variable {m : ℝ}

lemma error_bounds {z a b x y h : ℝ}
    (hz : z<20/10^140) (ha : a^2<1/10^150) (hb : b^2<1/10^150)
    (he : 8*h ≤ z+a*x+b*y-(100000*x^2+100*y^2)) :
    8*h+99*(x^2+y^2)<21/10^140 := by
  linarith only [hz,ha,hb,he,sq_nonneg (a-x),sq_nonneg (b-y),sq_nonneg x,sq_nonneg y]

lemma checked.major (h : checked r w t d m) :
    total m r w t d < 20/10^140 ∧
    (marginal m r w t d Jet.dx)^2 < 1/10^150 ∧
    (marginal m r w t d Jet.dy)^2 < 1/10^150 := by
  unfold checked Checks at h
  obtain ⟨_,_,_,ha,hb⟩ := h
  rw [Jet.val_real,eqn_value,Jet.val_real,env_value] at ha
  exact ⟨ha,hb⟩

lemma checked.distance (h : checked r w t d m) (hr : r∈Icc (94/100:ℝ) 1)
    (hw : w∈Icc (29/100:ℝ) (36/100)) (hl : Hot t d) (hm : 0<m) (hn : m≤400)
    (p : Site s u v) (hrs : r≤s) :
    8*(s-r)+99*((u-t)^2+(v-d)^2)<21/10^140 := by
  obtain ⟨ha,hb,hc⟩ := h.major
  apply error_bounds ha hb hc
  have hu := p.reward hw hm
  have hv := decreasing hr p.mass hw p.region hm hn hrs
  have hp := bend hr hw hl p.region hm
  linarith only [hu,hv,hp]

lemma Point.distance (b : Best k) (p : Site (summit k) t d) :
    summit k < (Point.R:ℝ)+3/10^140 ∧ |t-(Point.T:ℝ)|<1/10^70 ∧ |d-(Point.D:ℝ)|<1/10^70 := by
  obtain ⟨hr,hs,hl,hw,hm,hn⟩ := Point.ranges
  have hh := Point.lower b
  have hu := Point.support.distance ⟨by linarith only [hr],hs⟩ hw hl hm hn p hh.le
  have hx := sq_nonneg (t-(Point.T:ℝ))
  have hy := sq_nonneg (d-(Point.D:ℝ))
  refine ⟨by linarith only [hu,hx,hy],?_,?_⟩
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [sq_abs]
    linarith only [hu,hh,hy]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [sq_abs]
  linarith only [hu,hh,hx]

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
