module

public import ThreeBody.SpaceEarlyTorque

/-! # Differential inequality for the squared radial speed and the potential envelope. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}

def rate (P Z : Triple3) : ℝ :=
  (‖away Z‖^2 - (radial P Z)^2)/‖away P‖ + outward (away P) (away (masses.accel P))

lemma rate_lower (h : Room P) (Z : Triple3) :
    -(12*force ‖away P‖) ≤ rate P Z := by
  have ha := (abs_le.mp ((projection _ _ h.pos).trans h.accel)).1
  have hb : (radial P Z)^2 ≤ ‖away Z‖^2 := by
    simpa only [radial,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (projection _ (away Z) h.pos) 2
  exact ha.trans (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hb) (norm_nonneg _)))

lemma radius_deriv (h : Room (f t)) (hv : HasDerivAt f (deriv f t) t) :
    HasDerivAt (fun s => ‖away (f s)‖) (radial (f t) (deriv f t)) t :=
  Newton.Transport.length_deriv (away_deriv hv) h.pos

lemma speed_deriv (h : Room (f t)) (hv : HasDerivAt f (deriv f t) t)
    (ha : HasDerivAt (deriv f) (masses.accel (f t)) t) :
    HasDerivAt (fun s => radial (f s) (deriv f s)) (rate (f t) (deriv f t)) t := by
  have hp := h.pos
  have hh := ((away_deriv hv).inner ℝ (away_deriv ha)).div
    (radius_deriv h hv) hp.ne'
  convert! hh using 1
  rw [rate,real_inner_self_eq_norm_sq]
  unfold radial outward
  field_simp
  ring

lemma potential_rate (hr : 47/10 ≤ r) : HasDerivAt potential (-force r) r := by
  obtain ⟨ha,hb⟩ := weights hr (by norm_num : |(-6/5:ℝ)| ≤ 6/5)
  have h₁ : HasDerivAt (fun x : ℝ => x+5/9*(-6/5)) 1 r :=
    (hasDerivAt_id' r).add_const _
  have h₂ : HasDerivAt (fun x : ℝ => x-4/9*(-6/5)) 1 r :=
    (hasDerivAt_id' r).sub_const _
  convert! ((hasDerivAt_const r (4/9:ℝ)).div h₁ ha.ne').add ((hasDerivAt_const r (5/9:ℝ)).div h₂ hb.ne') using 1
  rw [force,meanSq]
  ring

lemma reserve_deriv (h : Room (f t)) (hv : HasDerivAt f (deriv f t) t)
    (ha : HasDerivAt (deriv f) (masses.accel (f t)) t) :
    HasDerivAt (fun s => reserve (f s) (deriv f s))
      (2*radial (f t) (deriv f t)*(rate (f t) (deriv f t)+12*force ‖away (f t)‖)) t := by
  have he := (potential_rate h.dist).comp t (radius_deriv h hv)
  convert! ((speed_deriv h hv ha).pow 2).sub (he.const_mul 24) using 1
  norm_num
  ring

lemma rate_nonneg (h : Room P) (hs : 0 ≤ radial P Z) :
    0 ≤ 2*radial P Z*(rate P Z+12*force ‖away P‖) :=
  mul_nonneg (by positivity) (by linarith only [rate_lower h Z])

lemma fast (h : Room P) (hs : 0 ≤ radial P Z) (hc : 9/2 ≤ reserve P Z) :
    21/10 < radial P Z := by
  have he := inverse_le h.dist
  have hh := h.pos
  have hp : 0 ≤ 1 / ‖away P‖ := by positivity
  unfold reserve at hc
  nlinarith only [hs,he,hp,hc]

end Early

end Burrau

end ThreeBody.Space
