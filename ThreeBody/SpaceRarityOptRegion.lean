module

public import ThreeBody.SpaceRarityOptCover2

/-! # The two free coordinates and a common enclosing rectangle -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator
variable {k r t : ℝ}

lemma hot (hk : 1<k) (hr : 94006/100000≤r) (h : Room k r t) : Hot t (k*t) := by
  have hp : 0<r := by linarith only [hr]
  have h₁ := (strip_of_room hk hp h).full (point hk hp h)
  obtain ⟨_,_,_,hh,hh'⟩ := h₁.screen cert_localization (fun _ _ => rfl)
  exact hh.near hh' ((press_eq hk h).symm ▸ hr) (fit_of_room hk h)

end Arc

namespace Hot
variable {t d u v : ℝ}

lemma pos (h : Hot t d) : 0<t := by linarith only [h.low]

lemma positive (h : Hot t d) : 0<d := by linarith only [h.left]

lemma le (h : Hot t d) : t<d := by linarith only [h.high,h.left]

lemma angle (h : Hot t d) : d/t*t=d := div_mul_cancel₀ _ h.pos.ne'

lemma strip (h : Hot t d) : Arc.Strip (d/t) t := by
  refine ⟨(one_lt_div h.pos).mpr h.le,h.pos,by linarith only [h.high],?_⟩
  rw [h.angle]
  linarith only [h.right]

lemma mid (h : Hot t d) (g : Hot u v) : Hot ((t+u)/2) ((d+v)/2) := by
  constructor <;> linarith only [h.low,h.high,h.left,h.right,g.low,g.high,g.left,g.right]

end Hot

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}

def divisor (t d : ℝ) := 2268-450*t-50000*t*t+52500*d*t*t
def width (r t d : ℝ) :=
  63-63*r-(4215+375*r)*t+((525*r+7575)*d-7500*t)*t+4500*d*t*t
def weight (r t d : ℝ) :=
  2575+125*r-((525*r+7575)*d+7500*t)+18000*d*t

def span (t d : ℝ) := 4*d-3*t

lemma replace_det (k t : ℝ) : divisor t (k*t)=Locator.det k t := by
  unfold divisor Locator.det
  ring

lemma replace_large (r k t : ℝ) : width r t (k*t)=Locator.large k r t := by
  unfold width Locator.large
  ring

lemma replace_small (r k t : ℝ) : weight r t (k*t)=Locator.small k r t := by
  unfold weight Locator.small
  ring

lemma span_bounds (h : Hot t d) : 117/100≤span t d ∧ span t d≤121/100 := by
  unfold span
  constructor <;> linarith only [h.low,h.high,h.left,h.right]

lemma divisor_bounds (h : Hot t d) : 2267≤divisor t d ∧ divisor t d≤2269 := by
  have ht := h.pos
  have hu := pow_le_pow_left₀ ht.le h.high 2
  have hl := mul_le_mul h.right hu (sq_nonneg _) (by norm_num)
  have hd := h.positive
  unfold divisor
  constructor <;> linarith only [hu,hl,h.high,ht,sq_nonneg t,mul_nonneg hd.le (sq_nonneg t)]

lemma weight_bounds (h : Hot t d) (hr : r∈Icc (94/100:ℝ) 1) :
    245≤weight r t d ∧ weight r t d≤326 := by
  have hm := mul_le_mul hr.2 h.right h.positive.le zero_le_one
  have hn := mul_le_mul hr.1 h.left (by norm_num) (by linarith only [hr.1])
  have hx := mul_le_mul h.right h.high h.pos.le (by norm_num)
  have hy := mul_le_mul h.left h.low (by norm_num) h.positive.le
  unfold weight
  constructor <;> linarith only [hm,hn,hx,hy,h.low,h.high,h.left,h.right,hr.1,hr.2]

lemma divisor_pos (h : Hot t d) : 0<divisor t d :=
  (by norm_num : (0:ℝ)<2267).trans_le (divisor_bounds h).1

lemma span_pos (h : Hot t d) : 0<span t d :=
  (by norm_num : (0:ℝ)<117/100).trans_le (span_bounds h).1

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
