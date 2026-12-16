module

public import ThreeBody.SpaceRarityLateral

/-! # Rates along the mass parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Filter
open scoped Topology
variable {k t : ℝ} {x : Triple ℝ}

/-- Right hand side of the system in the log k direction. -/
def side (a n r t d : ℝ) : Triple ℝ :=
  ⟨(525*a-225+525*t*n)*d,0,-(12*d/(4*d-3*t))*a*r*n⟩

def drift (k t : ℝ) :=
  solve (axis k t) (mate k t) (location k t) t (k*t)
    (side (axis k t) (mate k t) (location k t) t (k*t))

structure Variation (k t : ℝ) (x : Triple ℝ) : Prop where
  da : Dot (fun j => axis j t) x.u k
  dn : Dot (fun j => mate j t) x.v k
  dr : Dot (fun j => location j t) x.w k

lemma Lateral.variation (h : Lateral k t) : ∃ y, Variation k t y := by
  have ha := h.differentiable
  have hd := h.denom.ne'
  have hn : DifferentiableAt ℝ (fun j => mate j t) k := by
    unfold mate shareAt share
    unfold den at hd ⊢
    fun_prop (disch:=assumption)
  have hr : DifferentiableAt ℝ (fun j => location j t) k := by
    unfold location press
    fun_prop
  obtain ⟨u,hu⟩ := Dot.of_diff ha h.pos_k
  obtain ⟨v,hv⟩ := Dot.of_diff hn h.pos_k
  obtain ⟨w,hw⟩ := Dot.of_diff hr h.pos_k
  exact ⟨⟨u,v,w⟩,hu,hv,hw⟩

lemma Lateral.angle (h : Lateral k t) : Dot (fun j => j*t) (k*t) k :=
  ((Dot.arg h.pos_k).times (Dot.const k t)).coeff (by ring)

lemma Zone.opening (h : Zone k t) : 0<4*(k*t)-3*t := by
  linarith only [h.pos,h.ahead]

lemma Lateral.den (h : Lateral k t) :
    Dot (fun j => Arc.den t (j*t)) (-(525*(k*t))*t) k := by
  exact ((Dot.const k 63).plus (((Dot.const k 375).minus
    (h.angle.scale 525)).times (Dot.const k t))).coeff (by ring)

lemma Lateral.factor (h : Lateral k t) :
    Dot (fun j => Arc.factor j t) (12*(k*t)/(4*(k*t)-3*t)*Arc.factor k t) k := by
  have ht := h.pos_k
  have he := h.opening
  have hd := ((hasDerivAt_id' k).mul_const t).const_mul 4
  unfold Dot
  convert (((hd.sub_const (3*t)).pow 3).const_mul (278784*t)) using 1
  · funext j
    simp [Arc.factor]
  unfold Arc.factor
  norm_num
  field_simp
  ring

lemma Variation.system (j : Variation k t x) (h : Lateral k t) :
    System (axis k t) (mate k t) (location k t) t (k*t) x
      (side (axis k t) (mate k t) (location k t) t (k*t)) := by
  constructor
  · have he := (h.den.times j.dn).same
      ((((h.angle.scale 525).offset 125).times j.da).minus (h.angle.scale 225) |>.plus
        (Dot.const k 75)) h.pos_k (h.stays.mono fun _ hv => hv.linear)
    simp only [side]
    linear_combination he
  · have hn := j.dn.scale t
    have h₀ := (Dot.const k 1).minus ((j.da.plus hn).scale 36)
    have h₁ := (((j.da.scale 15).plus (hn.scale 5)).offset 3).scale (10*t)
    have he := j.dr.same (h₀.plus h₁) h.pos_k (.of_forall fun _ => rfl)
    simp only [side,c₀,c₁]
    linear_combination he
  have he := (h.factor.times j.da).same (((j.dn.times j.dr).square).scale 25)
    h.pos_k (h.stays.mono fun _ hv => hv.balance)
  have hp := h.admissible.spread
  have hr : 0<location k t := h.admissible.offset
  apply mul_left_cancel₀ (show 25*mate k t*location k t≠0 by positivity)
  simp only [side]
  linear_combination axis k t*he - (x.u+12*(k*t)/(4*(k*t)-3*t)*axis k t)*h.balance

lemma Lateral.rate (h : Lateral k t) : Variation k t (drift k t) := by
  obtain ⟨y,j⟩ := h.variation
  have he : y=drift k t :=
    (j.system h).answer h.toZone h.admissible.mean h.admissible.spread h.admissible.offset
  exact he ▸ j

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
