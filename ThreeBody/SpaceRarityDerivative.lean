module

public import ThreeBody.SpaceRaritySurplus

/-! # A rational sufficient test for strict decrease of the velocity surplus -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}
open Filter
open scoped Topology

def speedFactor (n r v w : ℝ) := 2*n*(11+2*r)*w+r*(11+r)*(3*v-n)
def loadFactor (k t : ℝ) :=
  speedFactor (gapRate k t) (pressureAt k t) (trackRate k t).v (trackRate k t).w

lemma Domain.radical_rel (h : Domain k t) : radical k t^2*spanAt k t=gapRate k t := by
  rw [h.radical_sq,div_mul_cancel₀ _ h.span_pos.ne']

lemma Local.span (h : Local k t) : Dot (spanAt k) (spanAt k t) t :=
  ((Dot.arg h.pos).scale k).scale 4 |>.minus ((Dot.arg h.pos).scale 3)

/-- The differentiated expression never divides by a small mean. -/
lemma Local.radical_rate (h : Local k t) :
    Dot (fun u => gapRate k u * radical k u)
      (radical k t * (3*(trackRate k t).v-gapRate k t)/2) t := by
  have dd : DifferentiableAt ℝ (radical k) t :=
    (h.first.dn.diff.div h.span.diff h.span_pos.ne').sqrt h.base_pos.ne'
  obtain ⟨z,hz⟩ := Dot.of_diff dd h.pos
  have he := (hz.square.times h.span).same h.first.dn h.pos (h.nearby.mono fun _ g => g.radical_rel)
  apply (h.first.dn.times hz).coeff
  linear_combination radical k t/2*he - (radical k t/2+z)*h.radical_rel

lemma Local.cost (h : Local k t) :
    Dot (speedCost k) (5*fractionAt k*radical k t*loadFactor k t/2) t := by
  have hr := h.first.dr
  have hp := ((hr.times ((Dot.const t 11).plus hr)).times h.radical_rate).scale (5*fractionAt k)
  have he : speedCost k=(fun u => 5*fractionAt k*((pressureAt k u*(11+pressureAt k u))*
      (gapRate k u*radical k u))) := by
    ext u
    unfold speedCost
    ring
  rw [he]
  apply hp.coeff
  unfold loadFactor speedFactor
  ring

def differenceRate (k t : ℝ) :=
  5808*changeRate k t-5*fractionAt k*radical k t*loadFactor k t/2

lemma Local.surplus_dot (h : Local k t) : Dot (surplus k) (differenceRate k t) t :=
  (h.budget.scale 5808).minus h.cost

lemma Domain.downward (h : Domain k t) (hb : changeRate k t<0)
    (hc : gapRate k t * (5*(k*t-t)*loadFactor k t)^2 <
      (11616*changeRate k t)^2*(4*(k*t)-3*t)^3) :
    differenceRate k t<0 := by
  let x := 5*fractionAt k*radical k t*loadFactor k t
  have hx : x^2<(11616*changeRate k t)^2 := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg h.span_pos.le 3)
    rw [← h.fraction] at hc
    have hx₁ : x^2*spanAt k t^3 =
        gapRate k t*(5*(fractionAt k*spanAt k t)*loadFactor k t)^2 := by
      unfold x
      linear_combination (5*fractionAt k*spanAt k t*loadFactor k t)^2*h.radical_rel
    rw [hx₁]
    exact hc
  have hx₂ := (sq_lt_sq.mp hx)
  rw [abs_of_neg (show 11616*changeRate k t<0 by linarith only [hb])] at hx₂
  change 5808*changeRate k t-x/2<0
  linarith only [neg_le_abs x,hx₂]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
