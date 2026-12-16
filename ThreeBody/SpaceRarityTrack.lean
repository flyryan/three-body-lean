module

public import ThreeBody.SpaceRarityLog
public import ThreeBody.SpaceRarityDrive

/-! # The three coordinate functions and their local derivatives -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set Filter
open scoped Topology

def mate (k t : ℝ) := shareAt k t (axis k t)
def location (k t : ℝ) := press (axis k t) (mate k t) t
def velocity (k t : ℝ) := rate (axis k t) (mate k t) (location k t) t (k*t)
def acceleration (k t : ℝ) := bend (axis k t) (mate k t) (location k t) t (k*t)

/-- Interior points have the whole curve locally available. -/
structure Interior (k t : ℝ) : Prop extends Zone k t where
  nearby : ∀ᶠ u in 𝓝 t, Zone k u

variable {k a b t : ℝ} {x : Triple ℝ}

lemma Zone.inside (ha : Zone k a) (hb : Zone k b) (ht : t∈Ioo a b) :
    Interior k t := ⟨ha.intermediate hb ⟨ht.1.le,ht.2.le⟩,ha.near hb ht⟩

lemma Interior.stable (h : Interior k t) : ∀ᶠ s in 𝓝 t, Interior k s :=
  (h.nearby.eventually_nhds).mono (fun _ hs => ⟨hs.self_of_nhds,hs⟩)

lemma Zone.admissible (h : Zone k t) : Point (axis k t) (mate k t) t (k*t) :=
  h.root.point h

lemma Zone.linear (h : Zone k t) :
    den t (k*t)*mate k t=(525*(k*t)-125)*axis k t-225*(k*t)+75 :=
  mul_div_cancel₀ _ h.denom.ne'

lemma Zone.balance (h : Zone k t) :
    factor k t*axis k t=25*(mate k t * location k t)^2 :=
  sub_eq_zero.mp ((along_eq _ _ _).symm.trans h.root.eq)

lemma Zone.pivotal (h : Zone k t) : 0<pivot (axis k t) (mate k t) (location k t) t (k*t) :=
  pivot_pos h h.admissible.mean h.admissible.spread h.admissible.offset

structure Rates (k t : ℝ) (x : Triple ℝ) : Prop where
  da : Dot (axis k) x.u t
  dn : Dot (mate k) x.v t
  dr : Dot (location k) x.w t

lemma Interior.rates (h : Interior k t) : ∃ x, Rates k t x := by
  have ha := axis_diff h.toZone h.nearby
  have hd := h.denom.ne'
  have hn : DifferentiableAt ℝ (mate k) t := by
    unfold mate shareAt share
    unfold den at hd ⊢
    fun_prop (disch:=assumption)
  have hr : DifferentiableAt ℝ (location k) t := by unfold location press; fun_prop
  obtain ⟨u,hu⟩ := Dot.of_diff ha h.pos
  obtain ⟨v,hv⟩ := Dot.of_diff hn h.pos
  obtain ⟨w,hw⟩ := Dot.of_diff hr h.pos
  exact ⟨⟨u,v,w⟩,hu,hv,hw⟩

lemma Zone.factor_dot (h : Zone k t) : Dot (factor k) (4*factor k t) t := by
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

lemma Zone.den_dot (h : Zone k t) :
    Dot (fun s => den s (k*s)) ((375-1050*(k*t))*t) t := by
  have ht := Dot.arg h.pos
  have hd := ht.scale k
  exact ((Dot.const t 63).plus (((Dot.const t 375).minus (hd.scale 525)).times ht)).coeff
    (by ring)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
