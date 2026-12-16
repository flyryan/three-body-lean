module

public import ThreeBody.SpaceRarityOptUnique

/-! # Upper bounds from a fixed weighted sum of the equation and inequality -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}

variable {m : ℝ}

/-- The multiplier m is chosen once at the test point. -/
def total (m r w t d : ℝ) : ℝ := firstForm r t d/fScale + m*(secondForm r w t d/gScale)
def marginal (m r w t d : ℝ) (i : Jet ℝ → ℝ) : ℝ :=
  i (Jet.real r w t d eqn)/fScale + m*(i (Jet.real r w t d env)/gScale)

lemma Site.reward (p : Site s u v) (hw : w∈Icc (29/100:ℝ) (36/100))
    (hm : 0<m) : 0≤total m s w u v := by
  rw [total,p.equation,zero_div,zero_add]
  exact mul_nonneg hm.le (div_nonneg (p.admissible w hw.1 hw.2) gScale_pos.le)

lemma decreasing (hr : r∈Icc (94/100:ℝ) 1) (hs : s∈Icc (94/100:ℝ) 1)
    (hw : w∈Icc (29/100:ℝ) (36/100)) (h : Hot t d)
    (hm : 0<m) (hn : m≤400) (hrs : r≤s) :
    total m s w t d - total m r w t d ≤ -8*(s-r) := by
  have he := eqn_slope hr hs h hrs
  have ha : (firstForm s t d-firstForm r t d)/fScale≤ -9*(s-r) :=
    (div_le_iff₀ fScale_pos).mpr (by linarith only [he])
  have hg := (env_slope hr hs hw h hrs).2
  have hb : (secondForm s w t d-secondForm r w t d)/gScale≤ (s-r)/500 :=
    (div_le_iff₀ gScale_pos).mpr (by linarith only [hg])
  have hc := (mul_le_mul_of_nonneg_left hb hm.le).trans
    (mul_le_mul_of_nonneg_right hn (div_nonneg (sub_nonneg.mpr hrs) (by norm_num)))
  rw [sub_div] at ha hc
  unfold total
  linarith only [ha,hc,hrs]

lemma bend (hr : r∈Icc (94/100:ℝ) 1) (hw : w∈Icc (29/100:ℝ) (36/100))
    (h : Hot t d) (k : Hot u v) (hm : 0<m) :
    total m r w u v - total m r w t d ≤
    marginal m r w t d Jet.dx*(u-t) + marginal m r w t d Jet.dy*(v-d) -
      (100000*(u-t)^2+100*(v-d)^2) := by
  have he := eqn_bend hr hw h k
  have ha : (firstForm r u v-firstForm r t d)/fScale ≤
      linear (Jet.real r w t d eqn) (u-t) (v-d)/fScale -
        (100000*(u-t)^2+100*(v-d)^2) := by
    have hf := (div_le_div_iff_of_pos_right fScale_pos).mpr he
    rw [sub_div (linear _ _ _),mul_div_cancel_left₀ _ fScale_pos.ne'] at hf
    exact hf
  have hb := mul_le_mul_of_nonneg_left
    ((div_le_div_iff_of_pos_right gScale_pos).mpr (env_bend hr hw h k)) hm.le
  rw [sub_div] at ha hb
  unfold total marginal
  unfold linear at ha hb
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [ha,hb]

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
