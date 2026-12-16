module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownArithmetic

/-! # A speed obstruction when the spread is too small -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Capacity
variable {a N t d : ℝ}

def middle (N t d : ℝ) :=
  d*t*(2969400*t - 1095444) + N*(d*t^2*(1834560*t - 3100230) +
    t*(t*(t*(11589480 - 8965530*t) - 379750) - 257055)) +
    t*(t*(4953900*t - 6181056) + 227850) + 113460

def tail (a N t d : ℝ) :=
  d*(28224000*t - 1095444) + N*(d*t*(27756540 - 78233400*t)
    + t*(t*(6923700*t + 23178960) - 1139250) - 257055) + t*(-4454100*t - 6181056) +
    a*(d*(-23020200*t - 3100230) + t*(11589480 - 12634650*t))

lemma middle_le (ht : 0<t) (he : t≤1/30) (hd : 0<d) (hn : 0<N) :
    middle N t d ≤ 122000 := by
  have h₁ : t*(11589480-8965530*t) - 379750 ≤ 10000 := by
    nlinarith only [he,sq_nonneg t]
  have h₂ : t*(t*(11589480-8965530*t)-379750)-257055 ≤ 0 := by
    linarith only [he,mul_le_mul_of_nonneg_left h₁ ht.le]
  have h₃ : t*(4953900*t-6181056) + 227850 ≤ 227850 :=
    add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith only [he]))
  have h₄ := mul_nonpos_of_nonneg_of_nonpos (mul_pos hd ht).le
    (show 2969400*t-1095444≤0 by linarith only [he])
  have h₅ := mul_nonpos_of_nonneg_of_nonpos (show 0≤d*t^2 by positivity)
    (show 1834560*t-3100230≤0 by linarith only [he])
  unfold middle
  linarith only [he,h₄,mul_le_mul_of_nonneg_left h₃ ht.le,
    mul_nonpos_of_nonneg_of_nonpos hn.le
      (add_nonpos h₅ (mul_nonpos_of_nonneg_of_nonpos ht.le h₂))]

lemma tail_le (ht : 0<t) (he : t≤1/30) (hd : 8/25≤d) (hf : d≤3/8)
    (hn : 0<N) (hu : N≤1/25) (ha : 0<a) :
    tail a N t d ≤ 0 := by
  have h₀ : 0<d := by linarith only [hd]
  have h₁ : d*(28224000*t-1095444) ≤ -49000 := by
    linarith only [hd,mul_le_mul_of_nonneg_left he h₀.le]
  have h₂ : t*(6923700*t+23178960)-1139250 ≤ 0 := by
    nlinarith only [ht,he,mul_le_mul_of_nonneg_right he ht.le]
  have h₃ : d*t*(27756540-78233400*t) +
      t*(t*(6923700*t+23178960)-1139250)-257055 ≤ 100000 := by
    have hdt : d*t ≤ 1/80 := by
      linarith only [he,mul_le_mul_of_nonneg_right hf ht.le]
    linarith only [hdt,mul_nonpos_of_nonneg_of_nonpos ht.le h₂,
      show 0≤d*t*t by positivity]
  have h₄ : d*(-23020200*t-3100230)+t*(11589480-12634650*t) ≤ 0 := by
    linarith only [hd,he,mul_pos h₀ ht,sq_nonneg t]
  unfold tail
  linarith only [ht,h₁,hu,mul_le_mul_of_nonneg_left h₃ hn.le,
    mul_nonpos_of_nonneg_of_nonpos ha.le h₄,sq_nonneg t]

lemma impossible (ht : 0<t) (he : t≤1/30) (hd : 8/25≤d) (hf : d≤3/8)
    (hn : 0<N) (hu : 2000*N ≤ 72*(1-30*t)) (ha : 0<a) :
    Narrow.P3 a N t d < 0 := by
  have h₀ : 0<d := by linarith only [hd]
  change d*(-1464120*t-44982)+N*middle N t d+t*(772632-233730*t)+a*tail a N t d<0
  have h₁ := middle_le ht he h₀ hn
  have h₂ := tail_le ht he hd hf hn (by linarith only [ht,hu]) ha
  linarith only [hd,he,hu,sq_nonneg t,mul_le_mul_of_nonneg_right hd ht.le,
    mul_le_mul_of_nonneg_left h₁ hn.le,mul_nonpos_of_nonneg_of_nonpos ha.le h₂]

end Capacity

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
