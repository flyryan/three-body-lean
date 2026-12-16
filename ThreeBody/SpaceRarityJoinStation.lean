module

public import ThreeBody.SpaceRarityJoinSlope
public import ThreeBody.SpaceRarityOptTotal

/-! # The four equations give a feasible stationary point and positive multiplier -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open Rarity.Opt Rarity.Arc Set

lemma multiplier {a b c d F G : ℝ} (hf : 0<F) (hg : 0<G) (hb : 0<b)
    (hu : G*b+400*(F*d)<0) (he : a*d-b*c=0) :
    ∃ m : ℝ, 0<m ∧ m≤400 ∧ a/F+m*(c/G)=0 ∧ b/F+m*(d/G)=0 := by
  have hv := mul_pos hg hb
  have hn : F*d<0 := by linarith only [hv,hu]
  have hd : d<0 := neg_of_mul_neg_right hn hf.le
  refine ⟨G*b/(-(F*d)),div_pos hv (neg_pos.mpr hn),?_,?_,?_⟩
  · rw [div_le_iff₀ (neg_pos.mpr hn)]
    linarith only [hu]
  · field_simp [hd.ne]
    linarith only [he]
  · field_simp [hd.ne]
    ring

variable {r w t d : ℝ}

structure Stationary (r w t d : ℝ) : Prop where
  point : Pin r w t d
  eq : firstForm r t d=0
  active : secondForm r w t d=0
  support : Opt.change.scalar r w t d=0
  tangent : (Jet.real r w t d eqn).dx*(Jet.real r w t d env).dy -
    (Jet.real r w t d eqn).dy*(Jet.real r w t d env).dx=0

lemma Stationary.site (h : Stationary r w t d) : Opt.Site r t d := by
  obtain ⟨hr,hw,ht⟩ := h.point.ranges
  refine ⟨ht,hr,h.eq,?_⟩
  intro z hz _
  have e := change_lower ht (by linarith only [hr.1] : 0≤r)
    (by linarith only [hw.1] : 0≤w) (by linarith only [hz] : 0≤z)
  rw [h.active,h.support,zero_mul,add_zero] at e
  exact e

lemma Stationary.balance (h : Stationary r w t d) :
    ∃ m, 0<m ∧ m≤400 ∧ marginal m r w t d Jet.dx=0 ∧ marginal m r w t d Jet.dy=0 :=
  multiplier fScale_pos gScale_pos h.point.slopes.1 h.point.slopes.2 h.tangent

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
