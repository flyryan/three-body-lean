module

public import ThreeBody.SpatialMassBandRule

/-! # Excluding an entire fixed split by one supporting quadratic -/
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

/-- The check uses a tangent at a single location and just one nonnegative
combination of the two constraints. All variation is along d = kt. -/
def height (m r w t k : ℝ) := total m r w t (k*t)
def tilt (m r w t k : ℝ) :=
  marginal m r w t (k*t) Opt.Jet.dx+k*marginal m r w t (k*t) Opt.Jet.dy

lemma cap_line (hr : r∈Icc (94/100:ℝ) 1) (hw : w∈Icc (29/100:ℝ) (36/100))
    (h : Hot t (k*t)) (hm : 0<m) (g : Opt.Site r u (k*u)) :
    0≤height m r w t k+tilt m r w t k*(u-t)-(100000+100*k^2)*(u-t)^2 := by
  have hh := g.reward hw hm
  have hb := Opt.bend hr hw h g.region hm
  unfold height tilt
  linarith only [hh,hb]

lemma impossible (hr : r∈Icc (94/100:ℝ) 1) (hw : w∈Icc (29/100:ℝ) (36/100))
    (h : Hot t (k*t)) (hm : 0<m)
    (he : 4*(100000+100*k^2)*height m r w t k+(tilt m r w t k)^2<0) :
    ¬∃ u, Opt.Site r u (k*u) := by
  rintro ⟨u,g⟩
  have hu := cap_line hr hw h hm g
  have hp : 0<4*(100000+100*k^2) := by positivity
  linarith only [he,mul_nonneg hp.le hu,
    sq_nonneg (tilt m r w t k-2*(100000+100*k^2)*(u-t))]

lemma outside (hr : r∈Icc floorLevel (1:ℝ)) (hw : w∈Icc (29/100:ℝ) (36/100))
    (h : Hot t (k*t)) (hm : 0<m)
    (he : 4*(100000+100*k^2)*height m r w t k+(tilt m r w t k)^2<0) :
    summit k<r := by
  have hh : 1<k := by
    simpa only [mul_div_cancel_right₀ _ h.pos.ne'] using h.strip.curve
  have hlo : (94/100:ℝ)≤r := (show 94/100≤floorLevel by norm_num [floorLevel]).trans hr.1
  by_contra! hx
  exact impossible ⟨hlo,hr.2⟩ hw h hm he (MassBand.place hr.1 ⟨hh,hx⟩)

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
