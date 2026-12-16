module

public import ThreeBody.SpaceRarityOptRegion

/-! # A polynomial constraint and a family of tangent bounds -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}

def energy (A N Z t d : ℝ) :=
  (d*(-1464120*t-44982)+t*(772632-233730*t))*Z*Z+
  N*((d*t*(2969400*t-1095444)+t*(t*(4953900*t-6181056)+227850)+113460)*Z+
    N*(d*t*t*(1834560*t-3100230)+t*(t*(t*(11589480-8965530*t)-379750)-257055)))+
  A*((d*(28224000*t-1095444)+t*(-4454100*t-6181056))*Z+
    N*(d*t*(27756540-78233400*t)+t*(t*(6923700*t+23178960)-1139250)-257055)+
    A*(d*(-23020200*t-3100230)+t*(11589480-12634650*t)))

def firstForm (r t d : ℝ) :=
  278784*width r t d*t*(span t d)^3*divisor t d - 25*(weight r t d*r)^2

def secondForm (r w t d : ℝ) :=
  11616*span t d*energy (width r t d) (weight r t d) (divisor t d) t d -
    5*7082460*(d-t)*r*(11+r)*
      (3*w*weight r t d-w^3*span t d*divisor t d)*divisor t d

set_option maxHeartbeats 1500000 in
lemma energy_eq (A N Z t d : ℝ) (hZ : Z≠0) :
    energy A N Z t d = Z^2*Narrow.P3 (A/Z) (N/Z) t d := by
  unfold energy Narrow.P3
  field_simp
  ring

lemma test_eq (k r t : ℝ) : firstForm r t (k*t)=test k r t := by
  rw [firstForm,replace_det,replace_large,replace_small,test]
  unfold span
  ring

def normal (r t d : ℝ) := Real.sqrt ((weight r t d / divisor t d) / span t d)

lemma normal_bounds (h : Hot t d) (hr : r∈Icc (94/100:ℝ) 1) :
    normal r t d∈Icc (29/100:ℝ) (36/100) := by
  obtain ⟨hn₁,hn₂⟩ := weight_bounds h hr
  obtain ⟨hz₁,hz₂⟩ := divisor_bounds h
  obtain ⟨hl₁,hl₂⟩ := span_bounds h
  have hs : 0<weight r t d := by linarith only [hn₁]
  have hz := divisor_pos h
  have hl := span_pos h
  have he : normal r t d ^ 2 = (weight r t d / divisor t d) / span t d :=
    Real.sq_sqrt (by positivity)
  have hg : 0≤normal r t d := Real.sqrt_nonneg _
  have hv := mul_le_mul hl₂ hz₂ hz.le (by norm_num)
  have hw := mul_le_mul hl₁ hz₁ (by norm_num) hl.le
  constructor
  · by_contra! hl'
    have hh := pow_lt_pow_left₀ hl' hg (by decide : (2:ℕ)≠0)
    rw [he,div_lt_iff₀ hl,div_lt_iff₀ hz] at hh
    linarith only [hh,hn₁,hv]
  by_contra! hu'
  have hh := pow_lt_pow_left₀ hu' (by norm_num) (by decide : (2:ℕ)≠0)
  rw [he,lt_div_iff₀ hl,lt_div_iff₀ hz] at hh
  linarith only [hh,hn₂,hw]

lemma normal_eval (h : Domain k t) : normal (pressureAt k t) t (k*t) = radical k t := by
  have hh := (h.inverse h.admissible).2
  unfold normal
  rw [replace_small,replace_det]
  change Real.sqrt (quotient k (pressureAt k t) t/spanAt k t)=_
  change quotient k (pressureAt k t) t=gapRate k t at hh
  rw [hh]
  rfl

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
