module

public import ThreeBody.SpaceRarityOptDistance

/-! # Decimal enclosures for the extremal ratio and its unique lighter split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Set

namespace Opt
open Rarity.Arc

/-- Decimal enclosure integers, with no rounding at the rightmost digit. -/
def ratioDigits : ℕ :=
  11701287937831214683541409849359812353545032947488639484239033338606949398292617144982032848540421894427060622554107284193
def curveDigits : ℕ :=
  327927615348411177847205687308991395106779113902055482523157242
def fractionDigits : ℕ :=
  486178721525869792013902539509145792410650450187419814895824

def digits (n a : ℕ) (z : ℝ) : Prop := a/((10:ℝ)^n)<z ∧ z<((a:ℝ)+1)/10^n

lemma ratio_bound {k : ℝ} (b : Best k) : digits 120 ratioDigits (onset k) := by
  obtain ⟨t,p⟩ := best_site b
  have hl := Point.lower b
  have hu := (Point.distance b p).1
  have hp := summit_pos b.curve
  rw [digits,onset,lt_div_iff₀ hp,div_lt_iff₀ hp]
  norm_num [ratioDigits,Point.R] at hl hu ⊢
  constructor <;> linarith only [hl,hu]

lemma curve_bound {k : ℝ} (b : Best k) : digits 60 curveDigits k := by
  obtain ⟨t,p⟩ := best_site b
  have ht := p.region.pos
  obtain ⟨_,hx,hy⟩ := Point.distance b p
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hy
  norm_num [digits,curveDigits,Point.T,Point.D] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> apply (mul_lt_mul_iff_left₀ ht).mp <;> linarith only [h₁,h₂,h₃,h₄]

lemma fraction_bound {k : ℝ} (b : Best k) : digits 60 fractionDigits (toShare k) := by
  obtain ⟨ha,hb⟩ := curve_bound b
  unfold digits
  constructor
  · apply share_left b.curve (by norm_num [fractionDigits])
    norm_num [curveDigits,fractionDigits] at ha ⊢
    linarith only [ha]
  apply share_right b.curve (by norm_num [fractionDigits])
  norm_num [curveDigits,fractionDigits] at hb ⊢
  linarith only [hb]

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
