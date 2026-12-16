module

public import ThreeBody.SpaceRarityOptForms

/-! # All tangent tests are necessary and the touching one is exact -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc Locator Set
variable {r w t d s u v k : ℝ}

lemma price_eq (h : Domain k t) :
    energy (width (pressureAt k t) t (k*t)) (weight (pressureAt k t) t (k*t))
      (divisor t (k*t)) t (k*t) =
      divisor t (k*t)^2*(yieldRate k t*7082460) := by
  obtain ⟨ha,hn⟩ := h.inverse h.admissible
  change meanSq k (pressureAt k t) t=Arc.track k t at ha
  change quotient k (pressureAt k t) t=gapRate k t at hn
  rw [replace_large,replace_small,replace_det,energy_eq _ _ _ _ _ h.determinant.ne']
  change _^2*Narrow.P3 (meanSq k (pressureAt k t) t) (quotient k (pressureAt k t) t) t (k*t)=_
  rw [ha,hn,yieldRate,div_mul_cancel₀ _ (by norm_num)]

lemma scale_normal (h : Domain k t) :
    weight (pressureAt k t) t (k*t)=gapRate k t*divisor t (k*t) := by
  have hn := (h.inverse h.admissible).2
  change quotient k (pressureAt k t) t=gapRate k t at hn
  rw [replace_small,replace_det]
  exact (div_eq_iff h.determinant.ne').mp hn

lemma tangent_identity (L n r g z x w a : ℝ)
    (hu : z^2*L=n) :
    11616*L*(a^2*(g*7082460))-
      5*7082460*(x*L)*r*(11+r)*(3*w*(n*a)-w^3*L*a)*a =
    7082460*a^2*(2*L*(5808*g-5*x*r*(11+r)*n*z)+
      5*(x*L)*r*(11+r)*L*(w-z)^2*(w+2*z)) := by
  subst n
  ring

lemma support_eq (h : Domain k t) (w : ℝ) :
    secondForm (pressureAt k t) w t (k*t) = 7082460*divisor t (k*t)^2*
      (2*spanAt k t*surplus k t +
        5*(k*t-t)*pressureAt k t*(11+pressureAt k t)*spanAt k t*
          (w-radical k t)^2*(w+2*radical k t)) := by
  rw [secondForm,price_eq h,scale_normal h,←h.fraction]
  exact tangent_identity _ _ _ _ _ _ _ _ h.radical_rel

lemma positive_factor (h : Domain k t) : 0<7082460*divisor t (k*t)^2 := by
  rw [replace_det]
  have := h.determinant
  positivity

theorem necessary (h : Domain k t) (hs : 0≤surplus k t) (hw : 0≤w) :
    0≤secondForm (pressureAt k t) w t (k*t) := by
  rw [support_eq h]
  apply mul_nonneg (positive_factor h).le
  have hm := h.span_pos
  have hh := h.radical_pos
  have hu : 0≤k*t-t := sub_nonneg.mpr h.ahead
  have hr : 0<pressureAt k t := h.admissible.offset
  positivity

theorem exact_normal (h : Domain k t) :
    secondForm (pressureAt k t) (radical k t) t (k*t)=
      7082460*divisor t (k*t)^2*(2*spanAt k t*surplus k t) := by
  rw [support_eq h,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,add_zero]

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
