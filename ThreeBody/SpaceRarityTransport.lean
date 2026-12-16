module

public import ThreeBody.SpaceRarityContinuity

/-! # Differentiating the branch with both signs of the first slope -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}
open Filter
open scoped Topology

lemma Domain.pivotal (h : Domain k t) :
    0<pivot (track k t) (gapRate k t) (pressureAt k t) t (k*t) := by
  have hn := h.net_neg h.root.toPositive h.root.mean
  change skew t (k*t)*pressureAt k t+gapRate k t*slope t (k*t)<0 at hn
  have hf := mul_neg_of_pos_of_neg (mul_pos (show (0:ℝ)<2 by norm_num) h.admissible.mean) hn
  have hp : 0<pressureAt k t*gapRate k t := mul_pos h.admissible.offset h.admissible.spread
  unfold pivot lever c₀ c₁
  unfold slope at hf
  linarith only [hf,hp]

variable {x y : Triple ℝ}

lemma Domain.answer (hc : Domain k t)
    (h : System (track k t) (gapRate k t) (pressureAt k t) t (k*t) x y) :
    x=solve (track k t) (gapRate k t) (pressureAt k t) t (k*t) y := by
  have go {a n r : ℝ} (hp : 0<pivot a n r t (k*t))
      (h : System a n r t (k*t) x y) : x=solve a n r t (k*t) y := by
    have hv : x.v=skew t (k*t)*x.u+y.u/den t (k*t) := by
      have hd := hc.denom
      unfold skew
      field_simp
      linear_combination h.second
    have hu : x.u=(2*a*(lever n r t*(y.u/den t (k*t))+n*y.v)+y.w)/pivot a n r t (k*t) := by
      apply (eq_div_iff hp.ne').mpr
      unfold pivot lever
      linear_combination h.first + 2*a*n*h.third + 2*a*(r+n*c₁ t)*hv
    unfold solve
    dsimp only
    rw [←hu,←hv,←h.third]
  exact go hc.pivotal h

structure Local (k t : ℝ) : Prop extends Domain k t where
  nearby : ∀ᶠ u in 𝓝 t, Domain k u

structure Speeds (k t : ℝ) (x : Triple ℝ) : Prop where
  da : Dot (track k) x.u t
  dn : Dot (gapRate k) x.v t
  dr : Dot (pressureAt k) x.w t

lemma Local.rates (h : Local k t) : ∃ x, Speeds k t x := by
  have ha := track_diff h.toDomain h.nearby
  have hd := h.denom.ne'
  have hn : DifferentiableAt ℝ (gapRate k) t := by
    unfold gapRate shareAt share
    unfold den at hd ⊢
    fun_prop (disch:=assumption)
  have hr : DifferentiableAt ℝ (pressureAt k) t := by unfold pressureAt pressAt press; unfold gapRate at hn; fun_prop
  obtain ⟨u,hu⟩ := Dot.of_diff ha h.pos
  obtain ⟨v,hv⟩ := Dot.of_diff hn h.pos
  obtain ⟨w,hw⟩ := Dot.of_diff hr h.pos
  exact ⟨⟨u,v,w⟩,hu,hv,hw⟩

lemma Domain.factor_dot (h : Domain k t) : Dot (factor k) (4*factor k t) t := by
  have hf : factor k = fun u => (278784*(4*k-3)^3)*u^4 := by
    ext
    unfold factor
    ring
  rw [hf]
  unfold Dot
  convert ((hasDerivAt_id' t).pow 4).const_mul (278784*(4*k-3)^3) using 1
  have := h.pos
  field_simp
  ring

lemma Domain.den_dot (h : Domain k t) :
    Dot (fun s => den s (k*s)) ((375-1050*(k*t))*t) t := by
  have ht := Dot.arg h.pos
  have hd := ht.scale k
  exact ((Dot.const t 63).plus (((Dot.const t 375).minus (hd.scale 525)).times ht)).coeff
    (by ring)

lemma Speeds.system (j : Speeds k t x) (h : Local k t) :
    System (track k t) (gapRate k t) (pressureAt k t) t (k*t) x
      (force (track k t) (gapRate k t) (pressureAt k t) t (k*t)) := by
  have ht := Dot.arg h.pos
  have hd := ht.scale k
  constructor
  · have he := (h.den_dot.times j.dn).same
      ((((hd.scale 525).offset 125).times j.da).minus (hd.scale 225) |>.plus (Dot.const t 75))
      h.pos (h.nearby.mono (fun _ hu => hu.linear))
    simp only [force]
    linear_combination he
  · have hn := ht.times j.dn
    have h₀ := (Dot.const t 1).minus ((j.da.plus hn).scale 36)
    have h₁ := (ht.scale 10).times (((j.da.scale 15).plus (hn.scale 5)).offset 3)
    have he := j.dr.same (h₀.plus h₁) h.pos (.of_forall (fun _ => rfl))
    simp only [force,c₀,c₁]
    linear_combination he
  have he := (h.factor_dot.times j.da).same (((j.dn.times j.dr).square).scale 25)
    h.pos (h.nearby.mono (fun _ hu => hu.balance))
  have hp := h.admissible.spread
  have hr := h.admissible.offset
  apply mul_left_cancel₀ (show 25*gapRate k t*pressureAt k t≠0 by
    have : 0<pressureAt k t := hr
    positivity)
  simp only [force]
  linear_combination track k t*he - (x.u+4*track k t)*h.balance

lemma Speeds.eq (j : Speeds k t x) (h : Local k t) : x=trackRate k t :=
  h.answer (j.system h)

lemma Local.first (h : Local k t) : Speeds k t (trackRate k t) := by
  obtain ⟨x,j⟩ := h.rates
  rw [←j.eq h]
  exact j

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
